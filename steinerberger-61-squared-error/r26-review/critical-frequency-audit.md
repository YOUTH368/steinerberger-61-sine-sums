# R26 independent strict source-first audit: arbitrary fixed pure-mode critical BL

Exact source-identical copies independently compiled in this neutral
directory, Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
warningAsError=true. New author oleans never used. Prior independent
critical and arbitrary-frequency-mode artifacts reused; direct
prerequisite checksums and logs recorded in EXACT-PREREQUISITES.
Every source-name overlap across the prior independent directories was
byte-compared with no mismatches.

* FrequencyBLBoundsPositivePower generalizes averaging, norm bounds,
  max-budget finite identities and sum-budget upper / clipped lower
  test machinery to p>1; no assertion of p>2 only or p≤1.
  Genuine fixed integer m≥1 dilation reduces Lipschitz bound by m,
  preserves sup bound, and atom contribution is average over grid.
* CriticalFrequencyLimits uses actual squared mass deficit from tail
  bounds and exact profile mass M_2=1/2, so n|mass−M_2|/log n→0.
  Prior actual critical first moment yields n halfMoment/log n→
  1/(2π)^2. Raw max finite identity under deficit, normalized
  max identity under eventual positive mass, sum upper by convex
  budget, lower by fixed ε clipped root-distance tests with coefficient
  tending to the upper bound as ε↓0. No unjustified simultaneous
  ε/n or frequency limit. Thus for any fixed m>0, both raw norm
  limits nD_n/log n→1/(4π²m), normalized→1/(2π²m).
* CriticalFrequencyMeasures lifts the same endpoints to Lean's genuine
  Measure ℝ with density n|E_n(mx)|² on (0,1], limiting grid atoms
  j/m (j=0,…,m−1), each 1/(2m); normalizing actual mass tends 1/2.
  Atoms have true IsProbabilityMeasure after normalization, and
  finite-n normalized measures eventually are probability measures.
  Test family is period-one continuous Lipschitz, so 0 and1 are
  identified; not unrestricted real-line BL. No arbitrary signed
  multi-frequency combination, no uniform growing m, no p≠2 exact
  limit assertion in critical endpoints.

All 3 new modules strict exit0, all 13 printed endpoint axiom sets
are exactly propext, Classical.choice, Quot.sound. No external write.
