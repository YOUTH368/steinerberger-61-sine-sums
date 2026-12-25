# Independent verification: exact Horner point evaluator

The eleven source files in SOURCE-SHA256SUMS were independently compiled from their exact source against a 216-source transitive project closure (205 previously independently replayed artifacts). Strict Lean 4.33.1, `-j1 -DElab.async=false -DwarningAsError=true`. All new modules exited 0; all 17 printed theorem endpoints depend only on the standard axioms `propext`, `Classical.choice`, `Quot.sound`. The numerical checker uses integer arithmetic and the endpoint `NormalizedQuarticGap.kernelCoarsePointHorner_bound_real` proves that its successful comparison bounds the actual real origin profile, not a finite proxy. This certifies the evaluator, not the completion of every concrete point comparison.

See verification.log. No author-compiled artifact was used for the new modules.
