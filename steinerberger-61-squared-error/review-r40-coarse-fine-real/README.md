# Independent verification: actual coarse/fine middle integral and transfer

The five sources recorded here were independently compiled from exact source against a 374-source transitive project closure (369 previously independently replayed artifacts). Strict Lean 4.33.1, `-j1 -DElab.async=false -DwarningAsError=true`. All five exited 0; the twelve printed endpoints depend only on subsets of the standard Lean axioms.

`NormalizedQuarticGap.coarseFine_actual_middle_real` proves the genuine weighted middle integral is less than 2.19 conditional only on all 272 real profile point bounds. `SineResonance.actualQuartic_normalized_sum_distinct_of_coarse_real_check` and the limsup and empirical-support companions transfer the same condition into the actual normalized quartic sum-budget discrepancy. The final unconditional aggregate is not part of this independently replayed release. See verification.log.
