<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Actual moving-ring lower estimate and rational target comparison

Related to Steinerberger's [sine harmonic sums](https://arxiv.org/abs/1610.04090).
This standalone supporting package separates a direct density lower
estimate from the rational-target comparison.

Let E_n be the actual centered sine harmonic-sum error, as defined by
the exact published source, and R_a(x) a nonnegative periodic
1-Lipschitz moving ring test of scale a, vanishing at the origin.
For every real p>1, there exists 0<b≤1 such that for all n≥2,

    n integral_0^1 R_(b/n)(x) |E_n(x)|^p dx ≥ b²/(16n).

The finite-error measure is actual, not a Fourier-mode proxy. The lower
bound is obtained by integrating on the interval (a/4,a/2], where
the actual error has a uniform a.e. threshold. A second theorem
gives a signed tested discrepancy ≥c/n eventually for any target test
functional A(a) bounded by C a².

For rational points represented in (0,1], the ring's positive values
force the reduced denominator q to satisfy aq>1. The exact rational
geometry and denominator counting imply a test bound A(a)≤C a² for
every nonnegative rational atom family with masses bounded by
D q^(-(2p+1)), p>1.

The final identification of the actual rational-atom target and
probability-normalized comparison is separate. This package does not
claim a closed sharp p>2 all-frequency BL norm rate or a result about
total variation.

## Exact verification
Five-source closure, SHA256SUMS includes every source. Base.lean is
the exact combined AlmostEverywhere.lean and LpRates.leanpart from
the public base revision 64cd9ee086786150844a0c9e123ac3f5866c0407.
The four new Lean modules were verified strictly by the author and the
source-first independent reviewer in a fresh separate five-source
rebuild, exit zero, standard axioms only. The independent core endpoint
check is CheckAll.lean; all 12 printed core declarations use only
propext, Classical.choice, Quot.sound. The other three module endpoints
also use only the standard axioms. The exact logs are included.
The test comparison retains the stated target-mass condition.

Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Prepare with `lake update` and `lake exe cache get`, then run
`sh replay.sh`. AI assistance was used. Lean source MIT; prose CC BY 4.0.
No priority claim.
