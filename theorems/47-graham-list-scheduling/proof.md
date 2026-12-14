# Graham's List Scheduling: $(2 - 1/m)$-Approximation for Makespan

## Historical Context

In 1966, Ronald L. Graham published *Bounds for Certain Multiprocessing Anomalies*, establishing one of the earliest and most celebrated approximation guarantees in theoretical computer science—predating even the formal theory of NP-completeness. Given $m \ge 1$ identical parallel machines and a sequence of jobs with processing times $p_1, \dots, p_n \in \mathbb{N}$, the **Makespan Minimization** problem ($P \parallel C_{\max}$) asks to assign each job to a machine so as to minimize the maximum total load (the **makespan**) across all machines.

**Graham's List Scheduling** processes the jobs in arbitrary order, greedily assigning each incoming job to a machine with the minimum current load. Graham proved that this simple online algorithm always achieves a makespan within a factor of $2 - 1/m$ of the optimal offline makespan, and that this bound is tight.

## Theorem Statement

Let $m > 0$ be the number of identical machines, `jobs : List Nat` be a list of job processing times, and `L : Fin m → Nat` be a machine load vector with makespan $\mathrm{makespan}(L) = \max_{i \in \mathrm{Fin}\,m} L(i)$.
- Any valid schedule is given by an assignment `assign : Fin jobs.length → Fin m`, inducing load vector `opt = scheduleLoads jobs assign`.
- Graham's greedy algorithm `listSchedule hm jobs` starts from the zero load vector and sequentially assigns each job to `minMachine hm L`.

Then for every valid schedule `assign`:
1. **Job Lower Bound (`job_lower_bound`):**
   $$\forall p \in \mathrm{jobs}, \quad p \le \mathrm{makespan}(\mathrm{opt}).$$
2. **Average-Load Lower Bound (`average_load_lower_bound`):**
   $$\sum_{p \in \mathrm{jobs}} p \le m \cdot \mathrm{makespan}(\mathrm{opt}).$$
3. **Graham's $(2 - 1/m)$-Approximation Theorem (`graham_list_scheduling_approx`):**
   $$m \cdot \mathrm{makespan}(\mathrm{listSchedule}\,hm\,\mathrm{jobs}) \le (2m - 1) \cdot \mathrm{makespan}(\mathrm{opt}).$$

## Proof Overview

- **Job & Average-Load Lower Bounds:** By structural induction on `jobs`, `scheduleLoads` preserves total load (`totalLoad (scheduleLoads jobs assign) = sumList jobs`) and places every job $p \in \mathrm{jobs}$ onto some machine, immediately yielding $p \le \mathrm{makespan}(\mathrm{opt})$ and $\mathrm{sumList}(\mathrm{jobs}) \le m \cdot \mathrm{makespan}(\mathrm{opt})$.
- **Graham's Inductive Invariant (`GrahamInv`):** After processing a prefix of jobs, the current load vector $L$ satisfies:
  1. $\mathrm{totalLoad}(L) = \mathrm{sumList}(\mathrm{processed})$, and
  2. for every machine $i$, either $L(i) = 0$ or there exists a processed job $p \le L(i)$ such that $L(i) - p \le L(k)$ for all machines $k \in \mathrm{Fin}\,m$.
  This invariant is preserved at each greedy step: when job $p$ is placed on $j = \mathrm{minMachine}\,hm\,L$, its pre-assignment load $L(j)$ is at most every machine's load (both before and after adding $p$), while all other machines retain their witnesses because loads are monotonically non-decreasing.
- **Deriving $(2 - 1/m)$:** Let $i^*$ be a machine achieving $L(i^*) = \mathrm{makespan}(L)$. If $L(i^*) = 0$, the bound is trivial. Otherwise, let $p \in \mathrm{jobs}$ be its witness job and $s = L(i^*) - p$, so $L(i^*) = s + p$ and $L(k) \ge s$ for every $k \in \mathrm{Fin}\,m$. Comparing $L$ pointwise with the load vector assigning $s + p$ to $i^*$ and $s$ to all other machines gives
  $$m \cdot s + p \le \mathrm{totalLoad}(L) = \mathrm{sumList}(\mathrm{jobs}) \le m \cdot \mathrm{makespan}(\mathrm{opt}).$$
  Combining this with $p \le \mathrm{makespan}(\mathrm{opt})$ yields
  $$m \cdot \mathrm{makespan}(L) = (m \cdot s + p) + (m - 1) \cdot p \le m \cdot \mathrm{makespan}(\mathrm{opt}) + (m - 1) \cdot \mathrm{makespan}(\mathrm{opt}) = (2m - 1) \cdot \mathrm{makespan}(\mathrm{opt}).$$

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration (`Algorithms.GrahamListScheduling`) |
|---|---|
| Machine loads, makespan, total load | `addJob`, `makespan`, `totalLoad`, `minMachine` |
| Graham's List Scheduling algorithm | `listScheduleAux`, `listSchedule` |
| Arbitrary valid schedule | `scheduleLoads` |
| Job lower bound (`p ≤ makespan opt`) | `job_lower_bound` |
| Average-load lower bound (`sum jobs ≤ m * makespan opt`) | `average_load_lower_bound` |
| Graham's $(2 - 1/m)$ theorem | `graham_list_scheduling_approx` |
