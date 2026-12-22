<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Harmonic sine sums: a finite-cutoff squared-error estimate

Let

    G_n(x) = sum_(k=1)^n (|sin(pi k x)| - 2/pi)/k,

and let G be the almost-everywhere log-sine limit constructed in
the [companion package](../steinerberger-61-cusp/README.md). Let
a_m = 4 / [pi (4m^2 - 1)] for positive m. The constant is

    C_2 = (1/2) sum_(m,l >= 1) a_m a_l gcd(m,l) / max(m,l).

For every integer n >= 1,

    | n integral_0^1 (G_n(x) - G(x))^2 dx - C_2 | <= 2/(pi^2 n).

Thus the squared L^2 error is C_2/n with an explicit error of at most
2/(pi^2 n^2). The endpoint is `SineSquareTail.centeredSquare_finite_error`
in [CenteredSquareFinite.leanpart](CenteredSquareFinite.leanpart).
Lean defines the constant using the equivalent coprime variables:
if g=gcd(m,l), A=m/g, B=l/g, then gcd(m,l)/max(m,l)=min(A,B)/(AB).
The integral in Lean uses Lebesgue measure restricted to (0,1],
which is equivalent to [0,1] up to a null set.

The derivation identifies the actual centered remainder with an
absolutely norm-summable weighted series of L^2 cosine tails, and
computes mixed correlations by matching frequencies. It then uses
a uniform reciprocal-square tail bound. This verifies the stated
p=2 estimate, not the p>1 weak-atom problem, sharpness of the error
constant, or a result about locations of local minima.

## Replay

In this directory, run `lake update && lake exe cache get`, then
`sh replay.sh`. Lean 4.33.1 and Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474` are pinned. Keep the
companion folder next to this one: the replay hashes and reuses its
unchanged log-sine source. The script builds fresh project imports,
assembles the endpoint, and checks with warnings as errors. The
endpoint uses only propext, Classical.choice, and Quot.sound.

The source problem is motivated by [Steinerberger's local-minima
paper](https://arxiv.org/abs/1610.04090). The present result is a
global squared-error estimate for its centered sums. AI assisted
the proof and formalization; independent replay is not journal peer
review. Lean sources are MIT; proof prose is CC BY 4.0.

## Nonresonant moving arguments

[Nonres.lean](Nonres.lean) proves `cosine_tail_nonresonant`: for
any real sequence z_n tending to x with sin(pi x) nonzero, the
signed finite cosine harmonic sum plus log(2 |sin(pi z_n)|)
tends to zero. The proof gives an eventual O(1/(n+1)) estimate
along the sequence. The exact 1849-byte module was independently
source-reviewed and strictly replayed with standard axioms only.
It does not establish the resonant scaling limit or the general
p > 1 atomic law.

## Candidate rational-point weight coefficients

[SquareRational.lean](SquareRational.lean) proves summability,
strict positivity of the leading constant, and relative bounds
on the arithmetic series W(q) for each real q >= 1:

    C <= q^5 W(q) <= (1 + 1/(4q^2-1))^2 C.

This is the candidate denominator weight derived by a paper-only
Fourier argument for squared-error rational concentration.
The strict independently replayed Lean theorem is solely about
the arithmetic series. Identification of W(q) with the atom of
the actual squared-error measure has NOT been formalized.

## Finite shifted cosine covariance

[CosineTailShifted.lean](CosineTailShifted.lean) extends the finite
orthogonality calculation to an integer-frequency cosine test
with absolute frequency at most n. It gives the two exact shifted
resonance conditions a*k - b*j = h and a*k - b*j = -h in the
integral of two finite cosine tails. Both indicators contribute
when h = 0. This is a finite-cutoff result, not a claimed
infinite-cutoff or weak measure limit.

## Infinite shifted correlation and arithmetic refinement

[WaveMulCLM.lean](WaveMulCLM.lean) implements bounded multiplication
by an integer-frequency cosine on the actual L2 space, identifying
its tested correlation with an iterated series. [ShiftedTailInfinite.lean](ShiftedTailInfinite.lean)
evaluates the terms of this actual infinite correlation using the
two shifted resonance conditions for |h| <= n. The series is iterated;
no exchange of arbitrary infinite sums or quantitative limit is claimed.

[ShiftedGridArithmetic.lean](ShiftedGridArithmetic.lean) identifies
integer solutions to m*k-l*j=h by the gcd divisibility condition,
describes the common-frequency progression modulo lcm(m,l), and
equates the two cutoff inequalities to a single strict cutoff.

[ReciprocalMidpoint.lean](ReciprocalMidpoint.lean) refines the
unshifted reciprocal-square tail: for every real x>0, with
S(x)=sum_{j>x} 1/j^2 over positive integers,

    |S(x) - 1/x - (x-floor(x)-1/2)/x^2| <= 9/x^3.

It establishes an explicit scalar second-order error, not a
second-order asymptotic for the actual squared norm. The new modules
were individually source-reviewed and strictly independently replayed.

## Actual second-order expansion and absence of a constant correction

Write I(n)=integral_0^1 (G_n-G)^2, where G_n is the original centered
weighted sine sum and G its actual almost-everywhere limiting function.
Let a_m=4/[pi(4m^2-1)], g=gcd(m,l), A=m/g, B=l/g, H=min(A,B).
For every integer n>=1 the new endpoint gives

    |I(n) - C2/n - D(n)/n^2| <= K/n^3,
    D(n) = sum_{m,l>=1} a_m a_l H^2/(2AB) ({n/H}-1/2),
    K = (9/2) sum_{m,l>=1} a_m a_l min(m,l) < infinity,

where C2 is the existing exact leading coefficient. Here braces denote
fractional part. The finite remainder sum is justified by the summability
of a_m sqrt(m). The arithmetic weighted estimate is in
[WeightedMidpoint.lean](WeightedMidpoint.lean); the actual endpoint
`centeredSquare_second_order_error` is assembled from
[CenteredSecond.leanpart](CenteredSecond.leanpart) and the unchanged
verified previous module (joined source SHA-256
41744f23dbd8eafe69021b84a7e65e93031f4aad6b8a3c7e17f61e303958375e).

[Oscillation.lean](Oscillation.lean) proves distinct limits along the
factorial and factorial-plus-one subsequences for a general summable
nonnegative weight family with integer moduli, provided one weight with
modulus greater than one is positive. [ActualOscillation.lean](ActualOscillation.lean)
specializes the theorem to the actual sine coefficients (the reduced
min modulus of the pair 2,3 is 2) and proves that the actual sequence
n^2(I(n)-C2/n) has no real limit. Thus there is no constant second term
B/n^2 with an o(n^-2) remainder. This is an actual norm statement, not
a weak measure expansion.

[ShiftGridBounds.lean](ShiftGridBounds.lean) independently establishes
the explicit shifted affine-grid reciprocal correlation error
(8+6|h|)/n under its stated real-parameter and cutoff inequalities.
The new bound is valid when 2|h|<=n. This scalar bound is not yet a
quantitative Fourier convergence theorem for the actual squared-error
measure.

The new endpoints were source-first audited by separate reviewers
and strictly replayed with Lean 4.33.1 / pinned Mathlib,
standard axioms only. AI assistance was used. No absolute novelty or
external peer-review claim is made.

## Explicit arithmetic constant and resonance-pair estimate

[MinSum.lean](MinSum.lean) uses nonnegative layer counting, exact
coefficient tails and the odd Basel sum to prove that the double
sum appearing in the remainder constant K is exactly 1/2. Thus
the arithmetic expression K=(9/2) times that sum is 9/4.
This separate file uses exactly the same coefficient formula; a
dedicated wrapper replacing K in the actual L2 endpoint is the
next integration step.

[ShiftedPairSum.lean](ShiftedPairSum.lean) gives exact summability and
reindexing of the integer shifted resonance-pair double series, and
proves that for positive m,l,n and integer h satisfying 2|h|<=n,

    |n * S(m,l,n,h) - 1_{gcd(m,l) divides h} gcd(m,l)/max(m,l)|
       <= (8+6|h|)/n,

where S is the actual sum over k,j>n with m*k-l*j=h, weighted
by 1/(k*j). Both the no-solution and progression cases are included.
The exact corrected source (spacing avoids a Lean notation conflict)
passed a fresh independent modular replay. This is a resonance-pair
theorem; the actual cosine-tested square-error measure estimate is
not yet established here.

These two files passed strict source-first independent replay under
the pinned versions; all checked axioms are standard.

### Related work

The motivating local-minima problem is described by Steinerberger,
[An amusing sequence of functions](https://arxiv.org/abs/1610.04090),
and Cheng, Mishne and Steinerberger,
[The Geometry of Nodal Sets and Outlier Detection](https://arxiv.org/abs/1706.01362).
General dilated-function L2 convergence and GCD correlations are
established background; see Aistleitner, Berkes, Seip and Weber,
[Acta Arithmetica 168 (2015), 221–246](https://doi.org/10.4064/aa168-3-2),
especially the [preprint](https://arxiv.org/abs/1407.5403), Section 3.
The contribution here concerns the explicit second-order error
for this particular centered sine family, not a new general GCD
correlation principle or a resolution of the motivating maxima problem.

## Exact generic oscillation extrema and paired resonance estimate

[OscillationExtrema.lean](OscillationExtrema.lean) strengthens the
generic weighted fractional-part oscillator from nonconvergence to
exact real liminf and limsup for any summable nonnegative weights w
and positive integer moduli H:

    liminf D(n) = -sum w/2,
    limsup D(n) = sum w*(1/2 - 1/H).

The lower and upper limits follow from universal bounds and the
factorial and factorial-minus-one subsequences, respectively.  The
actual residual has an explicit O(1/n) distance to its correction
sequence as proved above.  A dedicated actual liminf/limsup wrapper
is a separate integration step, rather than a claim that this generic
file alone states the actual sine residual theorem.

[ShiftedPairCombined.lean](ShiftedPairCombined.lean) combines the
two exact shifted resonance sums with shifts h and -h, including
the repeated term at h=0. Its scaled error compared with the
gcd-divisibility target gcd/(2*max) is bounded by (4+3|h|)/n
for positive m,l,n and 2|h|<=n. The connection to the actual
cosine-tested covariance and weighted error measure remains separate.

Both exact new modules passed independent mathematical review and
strict modular replay at the pinned versions; standard axioms only.

[SquareGridTarget.lean](SquareGridTarget.lean) separately formalizes a
generic summable nonnegative double-grid bounded test functional. It
proves the finite signed cosine grid sum, the associated gcd-divisibility
Fourier coefficient, and the reduced-rational grid indicator (one iff its
denominator divides the grid size). These are the limit functional's
arithmetic ingredients, not yet a Dirac-measure representation or
convergence of the actual sine errors. Exact independent strict replay
and mathematical review passed, four standard-axiom checkpoints.

## Actual error: exact extrema and explicit remainder; quantitative cosine modes

[ExactRemainder.lean](ExactRemainder.lean) identifies the actual
previous remainder constant with the exact arithmetic value 9/4,
then proves, for every n>=1,

    |I(n)-C2/n-D(n)/n^2| <= 9/(4*n^3).

This is an explicit bound, not a claim that 9/4 is the smallest
possible bound. [ActualOscillationExtrema.lean](ActualOscillationExtrema.lean)
proves the actual scaled second residual R(n)=n^2(I(n)-C2/n)
has exact real liminf -W/2 and limsup W/2-C2, where
W=sum_{m,l>=1} a_m a_l min(m,l)/(2 max(m,l)) and C2 is the
existing exact leading constant. Equivalently its extremal values are
the convergent sums of the actual correction weights times -1/2
and (1/2-1/H). This transfers the generic extremal subsequences
to the true centered-sine-square integral. It does not identify
the full cluster set.

[ShiftedCovarianceWrapper.lean](ShiftedCovarianceWrapper.lean) connects
the shifted resonance-pair bound to the actual unweighted cosine-tail
tested correlation. [ActualFourierError.lean](ActualFourierError.lean)
then uses the actual weighted L2 representative to prove for
n>=1 and integer h with 2|h|<=n,

    |n integral_0^1 (G_n-G)^2 cos(2*pi*h*x) dx - F(h)|
      <= (16+12|h|)/(pi^2*n),

where F(h)=sum_{m,l>=1} a_m a_l gcd(m,l)/(2 max(m,l))
over pairs whose gcd divides h. The theorem here has the stated
frequency range. [SquareGridMeasure.lean](SquareGridMeasure.lean)
independently realizes the generic bounded grid test functional
as a finite countable sum of Dirac measures; computes its mass
at any reduced rational p/q in [0,1); and proves concentration
on rational points. This is not a statement about the closed
topological support. The full weak convergence of the actual
squared-error measures to the grid measure is still separate.

These exact five modules passed source-first independent mathematical
review and strict same-byte replay on pinned Lean/Mathlib, using
standard axioms only.

[ActualSineReflection.lean](ActualSineReflection.lean) proves that
the sine-tested actual squared error vanishes by reflection about
1/2, for integer frequencies. The same exact source was independently
strictly replayed. This complements the cosine estimate; the passage
to arbitrary continuous tests is still separate.

[SquareGridSine.lean](SquareGridSine.lean) additionally proves exact
zero sine modes for the finite grids and their weighted test functional.
These roots-of-unity identities passed separate independent strict
replay; they do not alone prove weak convergence.

[ActualFourierAll.lean](ActualFourierAll.lean) extends the quantitative
actual cosine-mode estimate to **every integer h and every n>=1**:
when 2|h|>n, the actual total scaled mass is <=4/pi^2 and the
target coefficient has absolute value <=2/pi^2, which suffices
for the same (16+12|h|)/(pi^2*n) bound. The small-frequency
estimate is unchanged. All five endpoint checks passed strict
independent replay.

## Actual p=2 weak atomic limit on the unit circle

[ActualSquareMeasure.lean](ActualSquareMeasure.lean) defines the
actual finite prelimit measures nu_n = n*(G_n-G)^2 dx on the unit
interval and verifies their density, mass and integral identities.
[SquareCircleTest.lean](SquareCircleTest.lean) formalizes the
finite-measure complex circle test functional and passage from
convergence on Fourier characters to all continuous circle tests.
[ActualSquareWeak.lean](ActualSquareWeak.lean) joins the actual
all-frequency cosine discrepancy, the two zero sine identities,
the finite target grid measure and this density theorem:

    nu_n weakly converges on R/Z to
    sum_{m,l>=1} a_m*a_l/(2*max(m,l)) *
      sum_{0<=r<gcd(m,l)} delta_(r/gcd(m,l)).

For all continuous complex-valued functions on R/Z the tested
integrals converge. The complex Fourier character error is at most
(16+12|h|)/(pi^2*n) for each integer h and n>=1. This is genuine
actual squared-error weak convergence with the specified pure atomic
target, not a conditional covariance statement. It is neither
total variation convergence nor a result for every exponent p>1.

[SquareGridAtomBridge.lean](SquareGridAtomBridge.lean) identifies
the exact target mass B(q) at every reduced p/q in [0,1). It
equals the double weight sum restricted to m,l divisible by q;
in particular it is positive and depends only on q. With the
positive leading arithmetic constant kappa=leadSum in
SquareRational.lean, the exact inequality is

    0 <= q^5 * B(q) - kappa <= kappa/q^2.

Thus the individual atom mass has an explicit denominator-five
leading law with relative O(q^-2) error. The mass is the limiting
measure's point mass; the absolutely continuous prelimits themselves
have zero singleton masses. No claim about topological support being
only rational points.

All new exact modules passed separate source-first math review and
strict identical-source independent replay with standard axioms.

## Quantitative convergence for smooth tests

[ActualSquareQuantitative.lean](ActualSquareQuantitative.lean) proves
the error bound

    |nu_n(psi) - mu(psi)| <=
      [sum_h |c_h| (16+12|h|)]/(pi^2*n)

for finite Fourier polynomials psi, and for continuous complex
circle functions represented by a convergent Fourier series in
continuous-function norm with the stated weighted absolute
summability. [ActualSquareC2.lean](ActualSquareC2.lean) verifies the
smooth test criterion: if continuous circle functions f,f1,f2
provide everywhere first and second derivatives on periodic real
lifts, twice integration by parts, Parseval and the signed Basel
sum yield the bound

    [16 |fhat(0)| + (7/pi^2)
       sqrt((integral_0^1 |f2(x)|^2 dx)*(pi^2/3))]/(pi^2*n).

This is a C2 derivative-witness criterion; no quantitative
convergence speed is asserted for arbitrary continuous functions.
Both new modules passed source-first independent strict Lean replay
at the pinned versions, all formal checkpoints standard axioms.

## Uniform periodic approximation of the actual correction sequence

[OscillationPeriodic.lean](OscillationPeriodic.lean) shows that
D_R(n), the actual correction's truncated sum over reduced moduli
H<=R, is exactly R!-periodic (even though its sum may be infinite).
For all natural R,n,j,

    |D(n)-D_R(n)| <= 1/[pi²*(2R+1)²],
    |D(n+j*R!)-D(n)| <= 2/[pi²*(2R+1)²].

The proof uses the exact coefficient tail and summability, so the
actual oscillation D is uniformly approximable by periodic functions.
The scaled squared-error residual differs from D by its separately
proved O(1/n) bound; it is not asserted to be exactly periodic.
The full cluster set is not asserted to be an interval. All three
new checks passed independent strict exact replay.
