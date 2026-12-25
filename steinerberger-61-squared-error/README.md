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

## Uniform truncation for general p > 1

[GeneralLpTail.lean](GeneralLpTail.lean) proves an actual uniform
L^p truncation estimate for the centered error, not only a
formal Fourier coefficient comparison. For any finite real p>1,
n>=2, and M>=0, retain the first M elementary weighted cosine
tails in E_{n,M}, with the same sign convention as E_n=G_n-G.
Then

    n^(1/p) ||E_n-E_{n,M}||_p
      <= [2/(pi(2M+1))] C_p^(1/p),
    C_p = 4(logSinRateConst+2p)^p + 2/(p-1).

The constant logSinRateConst is defined in the pinned joined
source. This controls the discarded modes uniformly in n. The
finite-prefix local scaling and full general-p weak atom law
are not asserted here.

[GeneralPDenominator.lean](GeneralPDenominator.lean) supplies the
exact q^(2p+1) rescaling of real power integrals and the abstract
Banach-space profile approximation for p>=1 and q>=1; the
coefficient error is bounded by pi^3/(270q^2). Its power-mass
transfer theorem explicitly assumes the identification of the
rescaled integral with the profile norm to the p-th power. This
module alone does not identify the actual sine-limit atomic mass.

## Mean of the actual oscillation

[OscillationMean.lean](OscillationMean.lean) proves, for every N>=0,

    -1/32 <= sum_{0<=n<N} D(n) + N C2/2 <= 0.

This follows from the exact residue potential
r(r-H)/(2H), r=n mod H, and the exact summation of the
coefficient-weighted minimum. In particular the Cesaro mean of
D(n) is -C2/2. The actual scaled second residual also has this
Cesaro mean, by its separately proved vanishing difference from D.
The uniform unaveraged partial-sum bound is for D, not for the
actual residual itself.

## Third-order scalar reciprocal-square tail

[ReciprocalThird.lean](ReciprocalThird.lean) proves, with
F=x-floor(x)-1/2, the approximation

    tail(floor(x)+1) =
       1/x + F/x^2 + (F^2-1/12)/x^3 + error,

where |error| <= 7/x^4 for x>=1, and <=10/x^3 for all x>0.
The proof telescopes the exact rational identity for
1/t+1/(2t^2)+1/(6t^3). This is the arithmetic input to the
third-order correction; the actual integrated third-order
statement is not asserted by this module.

All four modules passed separate source-first mathematical
review and strict exact-source replay on the pinned versions,
with standard axioms only.

## Actual local cosine profile

[GeneralLpKernel.lean](GeneralLpKernel.lean) proves that, for each
fixed nonzero real y, the actual cosTailError n(y/n) converges to

    gamma + log(2*pi*|y|) + integral_0^1 (cos(2*pi*y*t)-1)/t dt,

using its continuous integrand extension at t=0. The right
Riemann-sum error in the harmonic difference is at most
|2*pi*y|^2/n for n>=1. The profile has the sign of cosTailError,
the negative of the omitted cosine tail. This is a pointwise
local limit, not the full general-p weak measure convergence.

## Actual third-order oscillatory expansion

[ActualThirdOrder.lean](ActualThirdOrder.lean) upgrades the
second-order estimate of the actual integral I_n to

    I_n = C2/n + D(n)/n^2 + T(n)/n^3 + o(n^-3),
    T(n) = sum_z w_z H_z (F_z(n)^2 - 1/12),

where w_z=correctionWeight, H_z=reducedH and F_z(n) is
centeredFraction n H_z. The series defining T(n) is absolutely
summable, dominated by the previously evaluated weighted minimum
series. The exact mixed L2 covariance identifies the residual
with the summed scalar third-order errors; dominated convergence
then proves n^3(I_n-C2/n-D(n)/n^2)-T(n) tends to zero.
This is the actual centered-sine squared integral, not a
truncation or formal arithmetic model. No uniform O(n^-4)
remainder or general-p weak law is asserted here.

Both new modules passed strict exact-source independent review
and replay, all printed axioms standard.

## Finite-prefix blow-up and actual limiting kernel integrability

[GeneralLpLocalProfile.lean](GeneralLpLocalProfile.lean) identifies
the pointwise microscopic limit of each finite Fourier prefix:
for any fixed real center r and y != 0, only those frequencies
m with (m+1)r an integer survive at r+y/n, and their limit is
the original negative coefficient times the scalar profile at
(m+1)y. No resonance assumption on r is needed.

[GeneralLpEnvelope.lean](GeneralLpEnvelope.lean) proves that the
actual scalar limiting profile K is in L^p(R) for every finite
real p>1, by the pointwise bounds for y != 0

    |K(y)|^p <= (logSinRateConst+2p)^p |y|^(-1/2), 0<|y|<=1,
    |K(y)|^p <= |y|^(-p),  |y|>1.

The single point y=0 does not affect integrability. This verifies
the kernel needed for general-p analysis.

[GeneralPKernelProfile.lean](GeneralPKernelProfile.lean) removes
the abstract norm-identification premise from GeneralPDenominator
for every real L^p(R) kernel (finite p>=1). The actual generic
profile sums are in L^p and coincide almost everywhere with
their Hilbert/Banach-space series. For any q>=1, writing
C=||K||_p, B_p(q) for the mass of the denominator-q profile,
and kappa_p for its squared-frequency limiting weighted profile
mass, it proves

    |B_p(q)-kappa_p/q^(2p+1)|
       <= [p(2*pi*C/9)^(p-1) pi^3 C/270] / q^(2p+3).

Here "mass" means the integral of the p-th power of the absolute
value; no positivity of kappa_p or actual weak limit is required
by the generic theorem.

[TruncatedMinSum.lean](TruncatedMinSum.lean) supplies a harmonic
bound for the third-order residual's truncated-minimum sum:
for n>=1, f_n(k)=k min(1,k/n) and H_n=sum_{k=1}^n 1/k,

    sum_{m,l>=1} a_m a_l f_n(min(m,l)) <= (8 H_n+4)/(pi^2 n).

The exact weighted layer-cake identity uses the coefficient
tail, and the bounds for increments below and above n. This is
a standalone arithmetic majorant.

All four exact modules passed source-first independent strict
replay with standard axioms. The full general-p weak atom law
is still not asserted.

## Third-order oscillation: exact upper limit and no constant

[ThirdOscillationExtrema.lean](ThirdOscillationExtrema.lean)
defines S=sum_z w_z H_z and proves -S/12<=T(n)<=S/6.
The subsequence n=k! has T(n)→S/6, while n=k!-1 has a strictly
smaller explicit limit (witness H=2). Because the actual scaled
third-order residual differs from T(n) by a sequence tending
to zero, the actual third-order scaled remainder
n^3(I_n-C2/n-D(n)/n^2) has no finite limit and its exact
limsup is S/6. No exact liminf is asserted. Six exact checkpoints
passed independent strict replay, standard axioms only.

[GeneralPKernelTail.lean](GeneralPKernelTail.lean) further proves
summability of the totient-weighted generic denominator masses
and the explicit tail for Q>=1,

    sum_{q>Q} phi(q) B_p(q)
       <= ((2*pi/9)||K||_p)^p * Q^(1-2p)/(2p-1).

It applies to arbitrary real L^p kernels for finite p>=1 and is
an upper bound, not a sharp totient asymptotic. Exact independent
strict replay passed three standard checkpoints.

## Explicit quantitative third-order actual expansion

[ActualThirdQuantitative.lean](ActualThirdQuantitative.lean) combines
the global and large-cutoff third-order reciprocal-tail estimates
with the truncated minimum majorant. For every n>=1,

    | n^3 (I_n - C2/n - D(n)/n^2) - T(n) |
        <= (40 H_n+20)/(pi^2 n),  H_n=sum_{k=1}^n 1/k.

Equivalently the absolute unscaled error in the three-term
expansion is at most (40 H_n+20)/(pi² n⁴). The classical
H_n<=1+log n estimate gives O(log n/n⁴) as n tends to infinity.
No sharpness of this upper bound or uniform O(n⁻⁴) without the
logarithm is claimed. ActualThirdQuantitative passed source-first
independent strict exact replay with only the standard axioms.

## Local weak limits for finite prefixes at general p > 1

[GeneralLpWindow.lean](GeneralLpWindow.lean) proves, for every
finite prefix M, real p>1, bounded continuous real test psi, and
fixed real center r, the local window limit

    n integral_{r-delta}^{r+delta} psi(x)|E_{n,M}(x)|^p dx
       -> psi(r) integral_R |P_{M,r}(y)|^p dy,

whenever the explicit localWindowSeparation M r delta c
condition holds (delta,c>0). It proves a global integrable
dominating envelope for the microscopic variable on expanding
windows and uses exact affine substitution. The separation
condition puts every resonant dilated window inside a half-cell
and keeps the nonresonant gaps bounded from zero.

[GeneralLpWindowSeparation.lean](GeneralLpWindowSeparation.lean)
proves existence of such positive delta,c for every finite M
and every real center r, and preservation upon shrinking delta.
Thus the local limit holds on sufficiently small windows
without an extra mathematical existence hypothesis.

[GeneralLpPartition.lean](GeneralLpPartition.lean) proves the
finite disjoint-window assembly plus the vanishing normalized
integral away from all prefix resonance centers. Its conditional
finite partition theorem explicitly requires separation,
containment, disjointness, a uniform positive gap on the
complement, and integrability of the tested functions. These
hypotheses still need to be discharged for a period of the
actual finite prefix. The full infinite-prefix weak law is not
asserted.

## Actual scalar kernel denominator masses

[ActualPDenominatorPlus.lean](ActualPDenominatorPlus.lean) applies
the generic L^p profile theorem to the previously established
actual cosTailErrorProfile, proving the explicit denominator
mass asymptotic with positive leading kappa_p for every p>1.
Every denominator mass B_p(q) is strictly positive for real
q>=1 (in particular every integer denominator). Positivity
uses the actual logarithmic upper bound of the scalar profile
for y>0, a finite coefficient-weighted logarithmic moment
and a nonempty interval where each weighted profile is
negative. This identifies actual profile masses but does not
yet identify them as the full general-p weak limit.

All four modules passed strict exact independent replay with
standard axioms only.

[GeneralPDensityComparison.lean](GeneralPDensityComparison.lean)
proves for arbitrary real L^p functions f,g, p>1 (no restriction
to finite measure),

    integral ||f|^p-|g|^p|
      <= p (integral |f-g|^p)^(1/p)
           (integral (|f|+|g|)^p)^((p-1)/p).

The pointwise power inequality and Holder's inequality prove this
L¹ density estimate including integrability. It is the stability
ingredient needed for transfer from a finite Fourier prefix to
the actual infinite series.

[GeneralPKernelTailPlus.lean](GeneralPKernelTailPlus.lean) extends
the generic tail result by the absolute discrepancy estimate

    sum_{q>Q} phi(q) |B_p(q)-kappa_p/q^(2p+1)|
      <= M_p Q^(-2p-1)/(2p+1),

with M_p the explicit coefficient in GeneralPKernelProfile, for
finite p>=1 and integer Q>=1. This is separate from the actual
identification of weak-limit atoms; it does not assert a sharp
totient leading asymptotic. It preserves earlier declarations
from GeneralPKernelTail; compile those modules separately rather
than importing both into the same file. Both modules passed
exact independent strict replay.

[GeneralLpGeometry.lean](GeneralLpGeometry.lean) explicitly
enumerates the finite resonant centers on a bounded interval
using integer resonance grids. For nonresonant endpoints, it
proves there are common sufficiently small mutually disjoint
local windows around all centers, with the required positive
separations and a uniformly positive gap on the remaining
region. Empty prefixes/center lists are included. This
discharges the geometric conditions of GeneralLpPartition;
integrability and finite-prefix limit assembly are distinct
steps. Exact independent strict replay passed all four checks.

## Actual finite-prefix weak limit on the entire circle

[GeneralLpPrefixIntegrable.lean](GeneralLpPrefixIntegrable.lean)
establishes integrability of the finite-prefix p-power density
against any bounded measurable real test on a compact interval,
for n>=2 and finite p>1, independently of any resonance-window
assumptions.

[GeneralLpCycle.lean](GeneralLpCycle.lean) proves the actual
whole-cycle limit for each fixed finite prefix M, every finite p>1,
and bounded continuous real period-one psi:

    n integral_0^1 psi(x)|E_{n,M}(x)|^p dx
      -> sum_{r in finite resonance centers (0,1]}
          psi(r) integral_R |P_{M,r}(y)|^p dy.

The centers are explicitly enumerated, with r=1 representing
the periodic endpoint. Shift the period interval to have
nonresonant endpoints, then apply the now-discharged finite
window partition conditions. No separation or integrability
premise remains in this theorem beyond the stated hypotheses.

[ActualPDensityTransfer.lean](ActualPDensityTransfer.lean)
proves the actual full-to-prefix discrepancy uniformly in n>=2
and M>=0 for all finite p>1 and globally bounded measurable
real psi with |psi|<=G:

    | n integral_0^1 psi |E_n|^p
       - n integral_0^1 psi |E_{n,M}|^p |
       <= G p A (3A)^(p-1)/(2M+1),
    A = (2/pi) scalarTailMassConst(p)^(1/p).

Here scalarTailMassConst is the explicit previously defined
scalar p-power envelope bound. This controls removal of the
Fourier-prefix truncation on the actual prelimit density; it
does not by itself identify the limit of the finite atomic
target masses as M tends to infinity.

All three modules passed source-first independent strict exact
replay with standard axioms only. Full general-p weak-circle
convergence still requires the infinite-prefix target
identification and assembly.

## Actual full center masses and rational denominator identification

[ActualPCenterMass.lean](ActualPCenterMass.lean) establishes, for
every fixed real center r and finite p>1, that the p-th power
mass of its finite-prefix microscopic profile converges to the
actual complete resonant weighted series mass as M tends to
infinity. It identifies the almost-everywhere scalar series
with the L^p Banach-space limit via absolute norm summability.

[ActualPRationalMass.lean](ActualPRationalMass.lean) proves that at
a reduced natural fraction a/q, q>0, the resonant modes
are precisely multiples of q (positive frequency m+1).
The actual full signed center profile is the negative of the
denominator-q profile by exact injective series reindexing,
and therefore its absolute p-th power mass is B_p(q). Thus
finite center profile masses converge to the actual strictly
positive denominator mass for every reduced rational center
and p>1. Both exact modules passed independent strict replay,
standard axioms only. The final countable-label domination and
weak-limit assembly remain separate.

## Full actual general-p weak-circle theorem (final assembly)

The preceding intermediate sections accurately delimit their own
individual module scopes. The general-p weak convergence described
as pending there is now completed by the final seven modules.

[GeneralLpRatCount.lean](GeneralLpRatCount.lean) proves exact
rational resonance membership using the reduced denominator and
summability of denominator^-s over rational cycle labels for s>2
by an injective denominator/numerator count. [ActualPCenterBound.lean](ActualPCenterBound.lean)
proves the uniform finite-prefix profile bound for reduced a/q,
p>1, M>=0:

    integral_R |P_{M,a/q}|^p
        <= [(2*pi/9)||K||_p]^p / q^(2p+1).

[ActualPResonanceMass.lean](ActualPResonanceMass.lean) proves both
actual center-mass convergence and the uniform denominator bound
for any center whose resonance membership is exactly divisibility
by q. [GeneralLpRatBridge.lean](GeneralLpRatBridge.lean) identifies
the actual finite-cycle weak sum with the sum over the exact
reduced rational cycle subtype, including zero weights outside
the finite support, and proves a summable-majorant convergence
theorem on this subtype.

[ActualPUniformLimit.lean](ActualPUniformLimit.lean) assembles the
actual uniform p-density approximation with successive prefix and
target limits. [GeneralLpAtomLimit.lean](GeneralLpAtomLimit.lean)
proves the finite-mode atomic target converges to the explicit
infinite rational denominator mass series.

**[ActualGeneralPWeak.lean](ActualGeneralPWeak.lean)** proves
the actual general-p weak-circle theorem:

For every finite real p>1 and every bounded continuous real
one-periodic test function psi,

    n integral_0^1 psi(x) |G_n(x)-G(x)|^p dx
      -> sum_{r in Q∩(0,1]} psi(r) B_p(den r).

The interval (0,1] is a representative of the unit circle. Here
G_n is the original centered harmonic sine sum, G its actual
pointwise-a.e. limiting representative, and B_p(q) is the
actual denominator profile's p-power mass from ActualPDenominatorPlus.
This is not a finite-mode approximation or only an abstract
conditional theorem. All atoms are strictly positive and, for
every fixed p>1, B_p(q)=kappa_p q^(-2p-1)+O_p(q^(-2p-3)),
with kappa_p>0, as independently verified earlier.

The final statement actual_general_p_weak_circle was checked
in Lean 4.33.1 with the pinned Mathlib revision by two separate
strict, identical-source replays. All final endpoints depend
only on propext, Classical.choice and Quot.sound. The proof
does not assert total variation convergence, the same scaling
at p=1, unbounded-test convergence, nor that the topological
support is only the rational points. It addresses a specific
centered-error weak-limit/asymptotic problem, not a solution of
every original question about local maxima of the sine sums.
The literature distinctions documented above remain applicable.

## Sharp actual total weak-atom tail for large denominators

[TotientPowerTailBase.lean](TotientPowerTailBase.lean) verifies a
uniform discrete reciprocal-power tail comparison.
[TotientPowerConvolution.lean](TotientPowerConvolution.lean)
establishes the absolutely convergent Mobius convolution for
the strict totient-weighted cutoff, including the reciprocal
zeta constant sum mu(d)/d²=6/pi².
[TotientPowerAsymptotic.lean](TotientPowerAsymptotic.lean)
therefore proves for s>1 the exact limit

    Q^(s-1) sum_{q>Q} phi(q)/q^(s+1)
       -> 6/[pi²(s-1)].

[ActualPSharpTail.lean](ActualPSharpTail.lean) uses the already
proved actual denominator mass estimates to show, for every
finite real p>1, the sharp actual phi-weighted limit

    Q^(2p-1) sum_{q>Q} phi(q) B_p(q)
       -> 6 kappa_p/[pi²(2p-1)].

The difference from kappa_p times the arithmetic tail is itself
bounded explicitly by M_p Q^(-2p-1)/(2p+1), with M_p the earlier
denominator coefficient constant.

**[ActualPRationalTailCount.lean](ActualPRationalTailCount.lean)**
proves that the denominator-q fiber in the actual rational
circle labels has exactly phi(q) elements (q=0 empty, q=1
the single label 1), and identifies the phi-weighted tail with
the actual weak-limit measure's tail over rational labels whose
denominator exceeds Q. The preceding sharp limit thus holds for
the actual target measure, not merely for a combinatorial model.
All five exact modules passed independent strict replay with
standard axioms. This is an asymptotic in the denominator cutoff,
not a finite-n weak-convergence rate.

## Quantitative local kernel ingredients for general p

[GeneralLpKernelRate.lean](GeneralLpKernelRate.lean) verifies the
explicit finite-n microscopic kernel difference for n>0,
y!=0 and |y|<=n/2:

    |cosTailError_n(y/n)-K_signed(y)|
      <= |2*pi*y|²/n + 1/n + pi*|pi*y/n|²/12.

The profile K_signed uses the actual cosine-error sign convention
in GeneralLpKernel. The bound comes from the harmonic constant,
Riemann sum, and log-sine half-cell estimates.
[GeneralLpUniformEnvelope.lean](GeneralLpUniformEnvelope.lean)
proves the power envelope for the finite prefix and its limiting
profile with no growing M-dependent coefficient, under the
stated window separation, delta<=c and n*c>=1.

Both modules passed independent strict replay. These are
finite-n local ingredients; a global quantitative general-p
test-function rate is not asserted by this package addition.

## Explicit error for the actual rational denominator tail

[TotientPowerErrorPointwise.lean](TotientPowerErrorPointwise.lean)
provides the finite-cutoff small and large divisor error estimates.
[ActualPRationalTailErrorCombined.lean](ActualPRationalTailErrorCombined.lean)
uses them with the actual rational label-count theorem to quantify the
preceding sharp tail law. For p>1 and integer Q>=1, with the prior
positive profile constant kappa_p and denominator error constant M_p,

    |sum_{den(r)>Q} B_p(den(r)) - 6 kappa_p Q^(1-2p)/[pi²(2p-1)]|
      <= kappa_p Q^(-2p) [2+log Q+2/(2p-1)]
         + M_p Q^(-2p-1)/(2p+1).

The sum is over the actual rational labels of the circle, not finite-n
sample values. Both exact modules were independently source-audited
and strictly replayed with only standard axioms.

## Quantitative finite-prefix proof ingredients

[GeneralLpPrefixRate.lean](GeneralLpPrefixRate.lean) gives the explicit
local pointwise finite-prefix difference and
[GeneralLpEnvelopeIntegrals.lean](GeneralLpEnvelopeIntegrals.lean)
computes the scalar envelope integral and tail. The rational-window
geometry is [GeneralLpQuantGeometry.lean](GeneralLpQuantGeometry.lean):
for M positive, the at most M² actual centers are separated by at least
M^-2, and windows of radius delta=1/(8 M²) are disjoint and inside a
shifted period. Nonresonant local modes have circle gap at least
c=1/(2M); off all windows every retained mode has gap at least delta.

[GeneralLpIntegralBound.lean](GeneralLpIntegralBound.lean) gives the
power difference and integrated envelope inequalities, and
[GeneralLpLocalIntegralRate.lean](GeneralLpLocalIntegralRate.lean)
proves the actual rescaled single-window integral error for bounded
Lipschitz tests with nonnegative sup and Lipschitz bounds G,L and
p>1, under the explicit separation and radius constraints. It is
unconditional as a local estimate; no unproved global partition bound
is used. [GeneralLpCutoffArithmetic.lean](GeneralLpCutoffArithmetic.lean)
verifies the arithmetic choices beta=(p-1)/(5p+4), alpha=3/(5p+4),
M=floor(n^beta), R=n^alpha and the elementary bounds for n>=32.
All exact ingredients have been separately source-audited and strictly
replayed. A global finite-n rate for the actual general-p measure is
not yet asserted by this package addition; the earlier full weak limit
remains proved independently of these quantitative ingredients.

[GeneralLpCutoffAlgebra.lean](GeneralLpCutoffAlgebra.lean) independently
checks the algebra combining the five elementary cutoff terms and the
explicit constant once the analytic estimates are available. It is
conditional on those estimates; the complete finite-period and
full-measure quantitative rate are not asserted by these ingredients.

## Complete actual general-p effective weak law

**[GeneralLpLipschitzRate.lean](GeneralLpLipschitzRate.lean)** now proves the
complete finite-n estimate for the actual centered harmonic sine error.
For all real p>1, integers n>=32, real continuous period-one tests ψ with
|ψ|<=G and Lipschitz constant L>=0,

    |n ∫_0^1 ψ(x)|G_n(x)-G(x)|^p dx - ∑_{r∈Q/Z} ψ(r) B_p(den r)|
       <= K_p (G+L) n^(-(p-1)/(5p+4)).

The target is the actual rational weak measure from ActualGeneralPWeak,
not a finite-prefix approximation. Write B=2/π, c0=2π²+2+log(2π),
S=4(c0+2p)^p+2/(p-1), U=B S^(1/p), K=1+4π²+π³/12,
C=p B^p(K+2). The explicit K_p equals
C(2+S)+B^p S+4B^p/(p-1)+(8B)^p+2pU(3U)^(p-1).
The proof assembles the exact disjoint-window finite-period integral,
uniform finite-prefix transfer on both sides, and optimizes the cutoff
M=floor(n^((p-1)/(5p+4))), R=n^(3/(5p+4)).
The exponent is not claimed optimal or uniform in p. No p=1 claim,
arbitrary-continuous effective rate, or total variation convergence.
The exact joined module embeds a separate copy of the cutoff algebra:
it is compiled independently from GeneralLpCutoffAlgebra, not
co-imported with it. All six named checkpoints passed strict exact
source independent replay using only standard axioms.

## Eventual strict decrease of the denominator mass

[AtomMassMonotone.lean](AtomMassMonotone.lean) proves for p>1 and real
q>=1 that B_p(q+1)<B_p(q) if M_p/q²<=κ_p/2 and
4M_p<κ_p(2p+1)q, where M_p is the earlier explicit denominator
error constant. In particular the actual masses are eventually
strictly decreasing at integer denominators. The result does not
assert monotonicity over the entire range or a derivative sign for
all real q. Both endpoints passed strict exact independent replay.

## Exact denominator cutoff at small atom-mass thresholds

[AtomThresholdExactCutoff.lean](AtomThresholdExactCutoff.lean) proves that for
every real p>1 there exists δ_p>0 such that, for each 0<t<δ_p, a finite
integer K satisfies B_p(q)>t if and only if 1<=q<=K (q a positive integer).
This concerns the actual target rational atom masses, not a surrogate.
The proof combines positivity, eventual strict decrease and decay to zero;
a finite exceptional initial set is handled by choosing δ_p sufficiently
small. Equality with the threshold is excluded, as required by the strict
inequality. This does not give a numerical δ_p or an asymptotic count of
the atoms exceeding the threshold. Both displayed checkpoints passed
independent exact strict Lean replay with the three standard axioms.

## Global strict decrease at p=2

[P2AtomMassGlobalMonotone.lean](P2AtomMassGlobalMonotone.lean) proves that
for the actual p=2 rational grid atom masses, A(q)>A(r) and
q^5 A(q)>r^5 A(r) for every pair of positive integers q<r.
Here the grid labels are reduced fractions a/q in [0,1), and q=1
is represented by 0 modulo one. The proof uses the exact positive
gcd-reduced series and termwise strict coefficient monotonicity.
This is global at p=2 and neither claims global monotonicity for
arbitrary p nor changes the earlier general-p eventual result.
All four checkpoints passed independent strict exact Lean replay.

## Fourier energy and box averaging

[P2LipschitzEnergyBoxParseval.lean](P2LipschitzEnergyBoxParseval.lean)
proves a finite H1 energy bound for Lipschitz continuous periodic
complex tests, extended to the full Fourier sum:
Σ_h h² |fhat(h)|² ≤ L²/16. The normalized box kernel of width
0<δ≤1 has Fourier coefficients whose squared absolute values sum
exactly to 1/δ. Both components are actual circle Fourier statements;
they are supporting ingredients for a sharper finite-n discrepancy.
The five checkpoints passed independent exact strict replay.

## Actual p=2 finite-n Lipschitz discrepancy with exponent 2/3

[P2SharpLipschitzRate.lean](P2SharpLipschitzRate.lean) proves the
actual finite-n estimate for complex continuous circle tests f,
with Lipschitz shift constant L and integer n≥1:

    |ν_n(f) − ν_∞(f)| ≤
      [16 ‖f‖∞/π² + (2 V + 23/π²)L] n^(-2/3),

where ν_n is n times the actual centered squared-error measure,
ν_∞ the exact p=2 rational grid target, and V its total mass.
The proof smooths by a box of width n^(-2/3), uses the Fourier
energy bound and box Parseval to control the smoothed weighted
Fourier coefficients, and applies the actual quantitative Fourier
discrepancy. The eleven checkpoints passed independent exact strict
Lean replay with only standard axioms. This is an improvement in
the upper bound, not a proof of optimality of exponent 2/3.
The exact joined module includes the H1/box source internally and
is compiled separately from P2LipschitzEnergyBoxParseval.lean;
do not co-import the two declarations under the same namespace.

## Mass-threshold distribution of the actual rational atoms (all p>1)

For fixed real p>1, write B_p(q) for the actual weight of an
individual rational-circle atom of reduced denominator q, and κ_p
for the earlier positive limiting coefficient of q^(2p+1) B_p(q).
Set t_X = κ_p / X^(2p+1). As X tends to positive infinity,
[ActualPAtomDistributionFinal.lean](ActualPAtomDistributionFinal.lean)
proves

    #{r : B_p(den r) > t_X} / X² → 3 / π²,
    X^(2p−1) Σ_{r : B_p(den r) ≤ t_X} B_p(den r)
       → 6 κ_p / [π² (2p−1)].

These count actual rational labels on the circle, not denominator
classes alone. The second endpoint includes atoms exactly at the
threshold. The proof uses the classical summatory totient
asymptotic, proved explicitly by Möbius convolution and dominated
convergence in
[TotientSummatory.lean](TotientSummatory.lean) and
[AtomThresholdPreparation.lean](AtomThresholdPreparation.lean).
[ActualPAtomCutoffIdentity.lean](ActualPAtomCutoffIdentity.lean)
provides exact prefix/tail identifications for sufficiently small
positive thresholds. No finite-X error bound for the threshold
asymptotics or priority claim is made here. These statements concern
the limiting atom measure, not the finite-n centered error.

All four new exact sources were separately rebuilt from the same
bytes by the independent reviewer, with warnings treated as errors.
The 13 named axiom checkpoints (including both distribution limits)
reported only propext, Classical.choice and Quot.sound.

## Quantitative mass-threshold count and cutoff location (all p>1)

For sufficiently large real X, with t_X = κ_p/X^(2p+1),
[ActualAtomThresholdLocation.lean](ActualAtomThresholdLocation.lean)
proves that there is a positive integer K such that |K−X|≤2 and
a reduced denominator q≥1 has B_p(q)>t_X if and only if q≤K.
The strict threshold convention is part of this conclusion.
[TotientPrefixRate.lean](TotientPrefixRate.lean) proves the
classical arithmetic estimate

    |Φ(N)/N²−3/π²| ≤ (2+log N)/(2N)  (integer N≥1),

where Φ(N)=Σ_{q≤N} φ(q), by explicit Möbius summation and rounding.
Using the exact rational-label count in
[ActualAtomThresholdCountRate.lean](ActualAtomThresholdCountRate.lean)
gives, eventually as X→∞,

    |#{r : B_p(den r)>t_X}/X²−3/π²|
        ≤ [2+log(2X)+15/π²]/X.

The same file proves the exact identity of complementary small-atom
mass with the denominator tail at K. This is a quantitative form of
the preceding sharp count asymptotic, not a finite-n weak-rate bound.
[AtomThresholdLocation.lean](AtomThresholdLocation.lean) and
[ThresholdPowerShift.lean](ThresholdPowerShift.lean) are independently
verified scalar threshold-inversion and inverse-power shift
ingredients. No optimality or priority claim is made for the
arithmetic error. The five newly listed sources passed strict author
and independent exact source replay, with only standard axioms at
their printed endpoints.

## Explicit complementary small-atom mass error (all p>1)

[ActualAtomThresholdMassRate.lean](ActualAtomThresholdMassRate.lean)
gives the corresponding quantitative result for the complementary
small-atom mass, including equality at the threshold. Set
β=2p−1>0, κ=κ_p, M=actualDenominatorErrorConst(p), and
c=6κ/(π²β). Write H_p(X) for the total mass of actual rational circle
atoms of individual mass at most κ/X^(2p+1). Eventually as X→∞,

    |X^β H_p(X) − c| ≤
       κ 2^(β+1)/X · [2+log(2X)+2/β]
       + M 2^(β+2)/[(β+2)X²]
       + c · 2β 2^(β+1)/X.

In particular the normalized error is O_p(log X/X). The proof
uses the actual integer cutoff |K−X|≤2, the explicit denominator
tail bound, and the independently checked inverse-power shift
estimate on [1/2,2]. The theorem concerns the limiting atomic
measure, not the finite-n weak convergence rate. The constants in
the error bound are not asserted optimal. This exact source passed
strict author compilation and independent source replay with
only standard axioms at both named checkpoints.

## Adaptive quantitative weak error over the full circle

[GeneralPAdaptiveActualRate.lean](GeneralPAdaptiveActualRate.lean) proves,
for every real p>1, p≠2, the following full finite-n estimate. Let G_n be
the centered sine sum, let G be its limiting representative, and set
μ_p to the rational atomic law constructed above. There is C_p>0 such
that for every n≥2 and every bounded real one-periodic Lipschitz test ψ,
with sup norm at most G₀ and Lipschitz constant at most L,

    | n∫₀¹ ψ(x)|G_n(x)−G(x)|^p dx − ∫ψ dμ_p |
      ≤ C_p (G₀+L) n^{−(p−1)/p}.

The precise Lean endpoint uses the actual rational atom series rather
than an abstract probability measure. The adaptive resonance windows,
local weighted profile, exterior error and omitted center tail are all
connected to the actual sine sum; no extra analytic model hypothesis
remains. The p=2 case is independently covered by the previously
verified O(n^(−2/3)) result, not by this module. No sharpness is claimed.
The exact dependency modules are compiled in topological order by replay.sh;
all SHA256SUMS entries and the reconstructed CenteredSecondJoined source
are checked before the relevant compilation.

Independent exact source replay: the full endpoint
`SineSquareTail.actual_general_p_adaptive_rate` and nine supporting printed
checkpoints compiled with Lean 4.33.1, the pinned Mathlib revision,
`-j1 -DElab.async=false -DwarningAsError=true`. All ten checkpoints use
only propext, Classical.choice and Quot.sound. The independent review matched
the stated finite-n inequality, including small n and the actual rational
target. This is machine verification and independent AI-assisted review,
not human peer review.

## Critical atom power summability and finite entropy

[ActualNormalizedRenyi.lean](ActualNormalizedRenyi.lean) concerns the
actual limiting rational atoms of the centered harmonic sine-sum error.
For each p>1 normalize the strictly positive atom masses B_p(q) by their
finite positive total C_p. Write P_p(r)=B_p(den r)/C_p for the resulting
probability masses on the rational circle. The module verifies that
these weights sum to one, and that for every real s,

    sum_{r in Q/Z} P_p(r)^s < infinity   iff   (2p+1)s > 2.

In Lean the finite-series condition is `Summable` (not a convention
assigning zero to a divergent tsum). The endpoint is excluded. This
identifies the Rényi power-summability threshold 2/(2p+1), and the
Shannon entropy sum −Σ P_p(r) log P_p(r) is finite. These are results
about the limiting atom law, not the finite-n error densities. No
complex meromorphic continuation or zeta-zero result is asserted.
The elementary weighted-power criterion is in
[NatWeightedPowerCritical.lean](NatWeightedPowerCritical.lean).

The exact endpoint and seven supporting checkpoints passed both author
and independent strict source replay with Lean 4.33.1 and the pinned
Mathlib; the only reported axioms are propext, Classical.choice and
Quot.sound. This is independent AI-assisted mathematical and machine
review, not human peer review.

## Actual bounded-Lipschitz upper estimate at p=2

[SharpPairGlobal.lean](SharpPairGlobal.lean) gives a sharper full-series
finite-n estimate. For n≥2 and a measurable real period-one test ψ
with |ψ|≤G and Lip(ψ)≤L, put E_n=centeredSine n−rateLimit,
s=2/π, and W=Σ_{m≥1} a_m log m, where
a_m=4/[π(4m²−1)]. The endpoint actual_sharp_test_upper proves

    |n ∫₀¹ ψ(x) E_n(x)² dx − squareGridEval coeff ψ|
    ≤ 4G s²/n + L B_n (3s²+2sW),

where B_n=∫₀¹ |cosTailError n x| dx. The series for W converges
and the existing pairTailL1_bound gives
B_n≤2[(logSinRateConst+2)·2/n+log(n)/n].
The existing exact squareGridMeasure_integral identifies the
rational-grid series functional with integration against the
actual finite atomic measure. Thus this is an actual
O((G+L) log(n)/n) upper estimate; no frequency cutoff remains.
The nearest-grid pair bounds are in
[SharpPairIntegratedJoined.lean](SharpPairIntegratedJoined.lean)
and [SharpPairTestsFullJoined.lean](SharpPairTestsFullJoined.lean).
The matching lower bound, sharp order and exact limiting
bounded-Lipschitz coefficient are not asserted as Lean-verified
by this package.

## Frequency L2 tail bound

[ActualFrequencyL2TailSplit.lean](ActualFrequencyL2TailSplit.lean)
proves, for every n,M≥1 and 0≤θ<3/2, that the actual
centered error minus its M-mode Fourier prefix satisfies

    n∫₀¹ |E_n(x)−E_{n,M}(x)|² dx
       ≤ 4 M^(−2θ) Σ gcdMomentTerm θ.

The nonnegative series on the right converges for θ<3/2,
as proved in [WeightedGcdTail.lean](WeightedGcdTail.lean).
This gives an arbitrarily close to cubic power of M in the
squared L2 error, uniformly in n, without claiming the
endpoint θ=3/2 or the full improved general real-p rate.
The coefficient covariance bound and exact L2 tail
representation are independently machine-checked sublemmas.

The five new modules of the frequency-tail closure were
strictly rebuilt by the author and a separate reviewer using
exact source, pinned Lean 4.33.1 and Mathlib,
-j1 -DElab.async=false -DwarningAsError=true.
The independently rebuilt binary modules are identical to
the author's corresponding compiled modules, and the older
eight prerequisite source modules match the earlier public
exact proof closure. All checked theorem axioms are
propext, Classical.choice and Quot.sound. This is a
machine check with independent AI-assisted review, not human
peer review.


### Independent p=2 replay scope

All ten new source modules were independently re-elaborated in
fresh named work directories after a separate source-first mathematical
audit. The final exact source SHA-256
9a09d3737de7390f8085035b6ea72ad72d6da2d0062384256b4a8f9fd83f3105
passed the author strict build and independent strict replay
(-j1 -DElab.async=false -DwarningAsError=true) using the independently
rebuilt new-module caches, with the current author-build directory
entirely excluded. The core integrated nearest-grid and general pair
test modules also passed those preferred flags with author paths
excluded. Some individually rebuilt supporting modules used default
asynchronous elaboration with warnings as errors; previously verified
exact historical prerequisites were reused. All printed checkpoints
use only propext, Classical.choice and Quot.sound. This is not a
claim of a single cold-start rebuild of every historical module.

The direct actual atomic-measure endpoint is now also supplied in
[SharpPairMeasureUpper.lean](SharpPairMeasureUpper.lean), theorem
actual_sharp_measure_upper. Its right-hand side substitutes the
explicit logarithmic bound for B_n, and its left-hand side uses
the actual integral against squareGridMeasure. The identical
source SHA-256 aaa8de978260319a612fb69aaa8c95fa768a4979f93c6e7ff75eae1a468454bc
passed separate author and independent strict replays with only
the standard three axioms. This is the full actual upper estimate,
not its asymptotic sharpness or the matching lower bound.

## Scalar oscillatory model and nonlinear mixing ingredients

The actual scalar cosine tail admits the quantified first Abel
expansion in [SharpScalarAbelBridge.lean](SharpScalarAbelBridge.lean)
with finite Abel identity in SharpScalarAbelFinite. For all n and
0<x≤1/2 the exact endpoint bounds

    |2 sin(πx) cosTailError(n,x) − sin((2n+1)πx)/(n+1)|
      ≤ 1/[(n+1)(n+2) sin(πx)].

[SharpDiagonalActualModelIntegralJoined.lean](SharpDiagonalActualModelIntegralJoined.lean)
integrates the corresponding squared-tail model on any interval
0<a≤b≤1/2, using W_n=1/(n+1). The absolute error in replacing
the weighted actual square integral by the integral of
W_n² sin²((2n+1)πx)/(4π²x) is bounded by

    W_n² W_(n+1)(1/a−1/b)+W_n²(b−a).

This is an actual controlled diagonal integral comparison, not
a complete lower bound or a proof of the bounded-Lipschitz limit.

For 1<p<2 the three finite mixing modules, culminating in
[SubquadraticModeMixing.lean](SubquadraticModeMixing.lean),
bound the signed p-power discrepancy between a finite sum
and its partition into groups by an ordered off-diagonal
mode-pair budget with coefficient powers p/2. They work for
arbitrary group assignments, not just resonant Fourier grids.
[NonlinearGroupPairControl.lean](NonlinearGroupPairControl.lean)
is an analogous nonnegative budget inequality for p>2,
conditional on the stated local and global Jensen estimates.
These finite inequalities are ingredients toward, but not a
verification of, sharp general-p weak convergence rates.

[BLConstantFinite.lean](BLConstantFinite.lean) and
[BLConstantSeries.lean](BLConstantSeries.lean) prove the exact
harmonic partial-sum identity and infinite series
Σ_{m≥1} 1/[m(4m²−1)²]=3/2−2 log 2. This is scalar algebra, not
an assertion of the actual bounded-Lipschitz limiting constant.

All nine new modules were separately source-audited and rebuilt
in independent strict Lean 4.33.1 replays (-j1,
-DElab.async=false, -DwarningAsError=true) as well as author
strict replays. All printed axioms were standard only. The
three Abel/diagonal compiled artifacts were byte-identical to
the author counterparts; earlier exact CenteredSecondJoined
and related verified prerequisites were reused. Additionally,
all ten earlier SharpPair upper modules and the direct actual
measure upper wrapper now have independent strict preferred-flag
replays; the final actual endpoints were rebuilt without
current author caches. The package does not yet assert complete
Lean verification of the sharp lower bounds or general-p rates.

## Exact actual diagonal scalar limit and noncritical-power ingredients

For every fixed 0<b≤1/2 the actual scalar tail has the limit

    (n²/log n) ∫₀ᵇ x cosTailError(n,x)² dx → 1/(8π²).

On the whole unit circle the corresponding integral weighted by
distance to the nearest integer has limit 1/(4π²).
The exact theorem and finite estimates are in
[SharpDiagonalLimitFullJoined.lean](SharpDiagonalLimitFullJoined.lean),
using the explicit oscillatory logarithmic integral bound in
[SharpOscillatoryLogDirect.lean](SharpOscillatoryLogDirect.lean).
This is a full actual scalar diagonal asymptotic, not the global
bounded-Lipschitz asymptotic; the latter must also address
off-diagonal terms and the signed test lower bound.

[SuperquadraticModeMixing.lean](SuperquadraticModeMixing.lean) gives
the exact finite signed mode-to-group inequality for p>2, with
nonnegative coefficient weights of total at most one. Its
ordered cross-group budget uses terms w_i w_j |v_i|^(p−1)|v_j|,
and the constant 4+(p+1)2^(p−1). The underlying signed group
inequality and weighted Jensen with a zero atom are verified,
not hypotheses on the actual infinite series.

[SharpZeroGroupActual.lean](SharpZeroGroupActual.lean) verifies
the dominant first-frequency lower bound for a finite actual
zero-assigned group on its positive half-cell, when the sine
phase has absolute value at least 9/10 and the stated small
reciprocal condition holds. This does not establish positive
phase measure or the integrated/global lower bound.

[SubquadraticResiduePower.lean](SubquadraticResiduePower.lean)
bounds the coprime reciprocal residue power sum by 2a/(1−r)
for 0<r<1. [SharpGroupedProfileBounds.lean](SharpGroupedProfileBounds.lean)
gives the finite weighted signed grouping comparison and
common-envelope p-power error, under the stated scalar
midpoint, exterior and envelope bounds. Actual full-series
integration and summation remain separate.

All eight new source modules passed strict author and separate
source-first independent replays of the exact bytes, using
Lean 4.33.1, pinned Mathlib and
-j1 -DElab.async=false -DwarningAsError=true.
All printed axioms were standard only. Prior exact verified
Abel/model/base dependencies were reused. The independent new
replays used fresh work directories and excluded current author
module caches. This is machine verification and independent
AI-assisted review, not human peer review or a result
establishing the sharp order of the global BL distance.

## Actual grid-diagonal limit, local off-diagonal cancellation and grouped lower window

[SharpGridDiagonalFullJoined.lean](SharpGridDiagonalFullJoined.lean)
proves the actual diagonal limit for the normalized distance to the
union of the first M+1 rational grids, for each frequency m≤M+1:
the scaled weighted cosine-tail square has limit
1/[4π² m (1+1/(2(M+1)))]. This is a single-mode diagonal, not
the whole quadratic weak-error measure.

[SharpOffdiagLocalACJoined.lean](SharpOffdiagLocalACJoined.lean) gives
the absolutely-continuous integration-by-parts estimate and common-root
oscillatory cancellation. [SharpCommonCellOffdiagJoined.lean](SharpCommonCellOffdiagJoined.lean)
applies it to two distinct actual frequencies on a positive common
root cell with a Lipschitz test vanishing at the root, with explicit
leading-frequency and remainder bounds. Global noncommon-cell
control and infinite-frequency aggregation remain separate.

[SharpGoodPhaseWindow.lean](SharpGoodPhaseWindow.lean) controls a
continuous sinusoidal good-phase cutoff on every interval of at
least two periods. [SharpZeroGroupWindowActual.lean](SharpZeroGroupWindowActual.lean)
combines it with the actual first-mode lower bound and proves an
integrated positive finite zero-group contribution, p>0, on the
stated positive half-cell window. No separate integrability assumption
is required. Other signed groups and full atom-discrepancy lower
bounds are not covered by this endpoint.

[ReciprocalCellIntegral.lean](ReciprocalCellIntegral.lean) establishes
the exact reciprocal-power integral around an arbitrary center,
for scale a>0, R>0 and real r<1, giving
2R^(1−r)/(a(1−r)), with integrability. A scalar ingredient for p<2.

The seven added sources have exact strict author and independently
rebuilt source-first verification, without current author module
caches. Their printed checkpoints use only standard axioms; previous
exact dependencies were reused within their recorded scope.
Machine verification is not peer review.

## Actual simple-root oscillatory product and subquadratic lower contribution

[SharpNoncommonActual.lean](SharpNoncommonActual.lean), building on
the AC amplitude, noncommon leading oscillation and actual remainder
modules, proves an explicit n-scaled tested product bound for two
distinct actual modes on a one-sided simple-root interval. The
hypotheses include a linear lower bound on one circle gap and a
positive uniform lower bound on the other. The actual full cell
cover and infinite weighted aggregation are separate.

[ActualSubquadraticPairGlobal.lean](ActualSubquadraticPairGlobal.lean),
using the actual pointwise and integrated nearest-branch bounds,
gives a uniform integral bound for 0<r<1 on any set having the
stated almost-everywhere cover by either internal nearest-grid
numerator branch of a coprime pair:
n∫|T_n(ax)T_n(bx)|^r ≤
n^(1−2r) · 8(1/2)^(1−r)/(1−r)^2.
The coverage requirement is explicit; this is not yet an
unconditional full-circle grouped bound.

[SharpTentRingScale.lean](SharpTentRingScale.lean) proves a positive
lower contribution for the actual finite zero-assigned group with
the periodic 1-Lipschitz tent-ring test. For p>1, 0<α≤1,
n≥2, nα≥40 and every positive prefix length M,
n∫₀¹ tentRing(α,x)|zeroGroupPrefix(n,M,x)|^p dx ≥
c_p α^(2−p)n^(1−p), with c_p=(coeff 0/200)^p/(6400π)>0.
The endpoint requires no assumed integrability. The tent-ring
test has support at nonzero interior rational centers only if
the denominator q satisfies αq>1. Other signed groups, the full
actual density and atom-error cancellation are not concluded here.

All twelve new exact sources passed strict author and separate
source-first independent compilation, using Lean 4.33.1/pinned
Mathlib, no current author caches, with standard axioms only.

[SubquadraticPairCoverGeometry.lean](SubquadraticPairCoverGeometry.lean)
establishes the internal closest branch for selected valid
nearest numerators on [0,1] under strict positive, non-tie gaps
when the two selected roots are not both endpoints.
[SharpNoncommonRate.lean](SharpNoncommonRate.lean) specializes
the actual large simple-root window, starting at root+1/n,
to an explicit O(1/n) tested-pair bound, under its local gap
and Lipschitz assumptions.

## Unconditional actual noncommon pair bound for subquadratic powers

[SharpNearestRootSelector.lean](SharpNearestRootSelector.lean)
constructs the measurable actual nearest lower-tie cycle-root
selector, including integer periodicity, exact distance and
arithmetic gcd folding. Roots and half-grid ties form null
exceptional sets.

[ActualSubquadraticSelectedPair.lean](ActualSubquadraticSelectedPair.lean)
now removes the additional coverage hypothesis from the earlier
actual subquadratic pair estimate. For all positive integer
frequencies m,l, n≥2 and 0<r<1, the actual selected noncommon-root
integral over [0,1] satisfies
n∫1_{different selected nearest cycle roots}|T_n(mx)T_n(lx)|^r dx
≤ n^(1−2r)·8(1/2)^(1−r)/(1−r)^2.
This includes equal frequencies (empty noncommon contribution) and
the exact gcd fold. It does not bound the entire nonlinear
infinite-mode mixture or its discrepancy from the atom law by itself.

[SharpCommonFullWindow.lean](SharpCommonFullWindow.lean) joins actual
small and large common-root window estimates for distinct positive
frequencies, bounded Lipschitz test vanishing at the root, and the
stated positive half-cell and cutoff conditions, yielding an actual
O(1/n) signed pair bound. [SharpOffdiagMeshGeometry.lean](SharpOffdiagMeshGeometry.lean)
gives exact right-halfmesh circle gaps, and
[SharpMeshReflection.lean](SharpMeshReflection.lean) verifies the
actual periodic reflection and Lipschitz transport.

[SharpNoncommonFullWindow.lean](SharpNoncommonFullWindow.lean) gives
the full one-sided simple-root window O(1/n) bound under its local
gap and cutoff hypotheses, using a separately verified tiny-window
estimate. [SharpMeshHalfRate.lean](SharpMeshHalfRate.lean) joins the
complete common/noncommon window estimates to prove the actual
uniform right-halfmesh O(1/n) bound for distinct coprime frequencies,
n≥2ab, each j<ab, and a bounded Lipschitz test that vanishes at zero.
The global whole-circle pair theorem requires the subsequent
partition sum and periodic gcd fold.

[ActualSubquadraticFiniteMixing.lean](ActualSubquadraticFiniteMixing.lean)
uses the unconditional selected-root pair result to bound the actual
finite signed Fourier-group mixing error for every finite positive
mode set M, arbitrary real weights w, 1<p<2, n≥2. Its n-scaled
integrated absolute error between the p-power of the actual sum
and the sum of its nearest-root group p-powers is at most
(p·2^(p−1)+1) n^(1−p)·8(1/2)^(1−p/2)/(1−p/2)^2
times (Σ_{m∈M}|w_m|^(p/2))². This is a full actual finite
group comparison, with no assumed pair estimate. Passage to
the infinite Fourier mixture and comparison to the rational
atom profiles remain separate.

All eleven new modules in this release passed author and separate
source-first independent strict exact-byte Lean 4.33.1 replay
using the pinned Mathlib, prior checked dependencies and no
current author caches, with all printed axioms standard.

## Actual global fixed-pair off-diagonal discrepancy

[SharpCoprimeOffdiagRate.lean](SharpCoprimeOffdiagRate.lean)
sums the full actual mesh and reflected halfmesh for distinct coprime
frequencies. [SharpCoprimeTestRate.lean](SharpCoprimeTestRate.lean)
adds the correct limiting mass term for a general bounded periodic
Lipschitz test. [SharpAllOffdiagRate.lean](SharpAllOffdiagRate.lean)
removes coprimality by the exact gcd fold. For each fixed distinct
positive pair m,l, the actual full unit-circle n-scaled test
discrepancy from its gcd-grid target is O(1/n), uniformly over
the given sup-norm and Lipschitz bounds. The eventual cutoff
and constant depend on the pair. [SharpOffdiagEventualDomination.lean](SharpOffdiagEventualDomination.lean)
is the pure summable-envelope limit lemma for subsequent weighted
off-diagonal aggregation. [SharpSubquadraticScaleChoice.lean](SharpSubquadraticScaleChoice.lean)
shows how a fixed sufficiently small tent scale makes the desired
positive term dominate the two signed loss terms, under an explicit
assumed discrepancy estimate. It is a conditional scalar assembly,
not a conclusion about the entire actual discrepancy.

[SharpDiagonalWeightedBoundJoined.lean](SharpDiagonalWeightedBoundJoined.lean)
proves the actual diagonal pair test comparison to its scalar
triangular-gap moment, summability of the diagonal coefficients,
and convergence of the finite included-grid diagonal sum to the
explicit candidate constant as the grid cutoff grows. The final
full-measure uniform diagonal/off-diagonal decomposition and
matching norm limit remain separate.

[SharpOffdiagUniform.lean](SharpOffdiagUniform.lean) proves the
actual entire weighted distinct-mode off-diagonal error vanishes
at the n/log n scaling of the n-normalized tested discrepancy,
uniformly over periodic Lipschitz tests with fixed sup-norm and
Lipschitz bounds. The actual diagonal is excluded. The still
separate final centered-measure decomposition and diagonal norm
sandwich are not asserted by this endpoint. All seven new exact
sources passed author's strict and independently rebuilt strict
Lean 4.33.1 replay, standard axioms and exact checked prior base.

## Actual full diagonal and finite rational-group ingredients

[SharpDiagonalAggregate.lean](SharpDiagonalAggregate.lean) proves
absolute summability of the n/log n scaled actual diagonal pair
test errors, and bounds the full absolute diagonal sum by
(4G/log n)Σ a_i² + L S_n Σ a_i²/(i+1), with
S_n the actual scalar diagonal moment converging to 1/(4π²).
The full centered-measure norm sandwich is a separate theorem.

[SharpNearestRootLocal.lean](SharpNearestRootLocal.lean) and
[SharpActualGroupedLocal.lean](SharpActualGroupedLocal.lean)
give the exact measurable nearest-root criterion away from
the null half-grid exceptions, and identify the finite actual
group at each rational r of denominator q in its rescaled
local coordinate with the resonant finite sum over q|a,
|ay|≤n/2. The actual group is periodic.
[SharpSubquadraticFourierWeights.lean](SharpSubquadraticFourierWeights.lean)
proves actual Fourier-weight summability of |w_a|^(p/2)
for every p>1, hence the finite signed Fourier-group mixing
error estimate for 1<p<2 has a bound of order n^(1−p)
uniform in the finite truncation size. Passage to the actual
infinite grouped measure and the atom discrepancy remains
separate.

[SharpCenteredDecomposition.lean](SharpCenteredDecomposition.lean)
identifies the scaled tested discrepancy of the actual centered-sine
density from its exact rational atomic limit with an absolutely
summable weighted pair series. The exact diagonal plus off-diagonal
split includes the genuine square-grid measure test, not an
auxiliary surrogate. Bounded measurable tests suffice for the
identities; subsequent uniform estimates require the respective
Lipschitz and periodicity hypotheses.

[SharpBLNormBase.lean](SharpBLNormBase.lean) defines the actual bounded
Lipschitz discrepancy using periodic test functions with sum of
sup-norm and Lipschitz budget at most one. The actual supremum
upper bound follows from a uniform test inequality, and each
admissible signed test supplies a norm lower bound. The module
establishes admissibility of the normalized finite-grid cusp
tests. It is a norm framework rather than the asymptotic limit.

[SharpBLConstantClosed.lean](SharpBLConstantClosed.lean) proves the
closed form (6−8 log 2)/π⁴ of the exact candidate diagonal BL
coefficient. It identifies the series, not by itself the actual
full norm limit.

[SharpBLUpper.lean](SharpBLUpper.lean) proves the actual bounded-
Lipschitz norm upper limiting coefficient using the exact centered
decomposition, diagonal aggregate and uniform off-diagonal vanishing.
[SharpBLGridPrefix.lean](SharpBLGridPrefix.lean) proves the exact
finite included-grid diagonal lower contribution and convergence of
its coefficient to the closed-form BL candidate as the finite grid
grows. The omitted diagonal tail and matching full norm lower limit
remain separate in this release.

All nine new modules in this release passed author-side and separate
independent strict exact-source Lean replay with standard axioms,
using the pinned previously checked dependency closure. This is
AI-assisted machine verification, not human peer review.

## Complete actual sharp bounded-Lipschitz limit at p=2

For the actual centered Fourier sine-harmonic error, let μ_n be
n|G_n−G|² dx over the unit circle, and let μ be its exact rational
atomic limit (the actual square-grid measure, defined in the
prior modules, not a surrogate). Write D_n for the supremum of
|∫ψ d(μ_n−μ)| over real period-one tests satisfying the sum
budget ||ψ||∞+Lip(ψ)≤1. The real periodic Lipschitz convention
equals the usual circle-distance convention, as checked in
[SharpBLTorus.lean](SharpBLTorus.lean).

The **actual unconditional exact theorem** is
[SharpBLLimitClosed.lean](SharpBLLimitClosed.lean):
SineSharpLower.actual_BL_norm_exact_limit_closed,
lim (n/log n) D_n = (6−8 log 2)/π^4.
The constant is positive (approximately 0.0046692), so the
actual BL convergence rate is exactly of order log(n)/n.
This is not total variation convergence, and it does not assert
the sharp norm rates for the noncritical real exponents p≠2.

The proof uses the exact actual diagonal/off-diagonal series
decomposition from the preceding release, the uniform vanishing
of the entire weighted distinct-mode contribution, the actual
diagonal uniform upper bound, and finite-grid cusp lower tests.
[SharpTailMaskGeneric.lean](SharpTailMaskGeneric.lean) gives
the exact finite prefix/tail splitting of a summable series.
[SharpDiagonalTailMasked.lean](SharpDiagonalTailMasked.lean)
bounds the omitted diagonal tail uniformly in the test, then
its limit vanishes as the finite grid grows.
[SharpBLLimitAssembly.lean](SharpBLLimitAssembly.lean) proves
the matching liminf and limsup using these three tail facts;
[SharpBLLimitMasked.lean](SharpBLLimitMasked.lean) discharges
all of them for the actual density and actual atom law. No
auxiliary analytic hypotheses remain in either final theorem.
The scalar closed-form series identity is in the preceding
[SharpBLConstantClosed.lean](SharpBLConstantClosed.lean).

All six newly added source files, including the unconditional
endpoint and closed form endpoint, passed author strict and
separate independent fresh exact-source Lean replays using
Lean 4.33.1, pinned Mathlib and
-j1 -DElab.async=false -DwarningAsError=true. All printed
axioms are standard (propext, Classical.choice, Quot.sound).
The new exact-source independent closure used earlier exact
independently checked caches, not current author artifacts;
the historical full dependency closure was not cold-rebuilt
in one invocation. Full ordered replay and source SHA manifest
are supplied. Machine checking and independent AI-assisted
review are not human peer review or a priority certification.

## General-p rational profile ingredients and positivity

[SharpBLPositive.lean](SharpBLPositive.lean) proves the strict
positivity of the previously verified exact p=2 BL limit
constant from its positive diagonal series.

[SharpProfileMajorantIntegral.lean](SharpProfileMajorantIntegral.lean)
gives a scalar three-region integrable envelope and exact
integral estimates, with the appropriate rate orders for
1<p<2 and p>2. It does not itself establish the actual norm
asymptotic. [SharpActualRationalProfiles.lean](SharpActualRationalProfiles.lean)
identifies the actual finite selected-root profile in
scaled local rational coordinates, including the almost-everywhere
identity, exterior zero and measurability.
[SharpRationalConditionalBounds.lean](SharpRationalConditionalBounds.lean)
proves actual per-rational bounds conditional on an explicit
scalar midpoint estimate. [SharpRationalPointwiseParametric.lean](SharpRationalPointwiseParametric.lean)
and [SharpRationalParametricIntegral.lean](SharpRationalParametricIntegral.lean)
give the actual weighted pointwise and integrated per-rational
profile errors under explicit scalar majorant and midpoint
assumptions; the denominator q scaling is exact.
[SharpRationalCircleTransport.lean](SharpRationalCircleTransport.lean)
identifies the selected-root circle integral exactly with its
rescaled lifted integral on the real line.
The remaining aggregation and discharging of interface assumptions
are required for the sharp general-p norm statement.

[SharpBLMaxNorm.lean](SharpBLMaxNorm.lean) proves the same
actual p=2 closed-form norm asymptotic for the alternative
max-budget convention max(||ψ||∞, Lip ψ)≤1. The larger test
ball has the same optimized leading coefficient; this is an
unconditional actual norm theorem.

All eight added source modules passed strict author and separate
independent fresh exact-source replay, with standard axioms only
and the pinned previously checked dependency closure.

## Direct rational-prefix and probability-normalization estimates

The exact finite Fourier prefix is regrouped by reduced rational
points in [SharpRationalPrefixIndex.lean](SharpRationalPrefixIndex.lean).
[SharpPrefixMassDirect.lean](SharpPrefixMassDirect.lean) identifies
its rational limiting profile and bounds its mass by the inverse
square of the denominator up to an explicit coefficient.
[SharpGroupPowerIntegrable.lean](SharpGroupPowerIntegrable.lean)
proves integrability for the actual rational group.
[SharpWeightedFiniteGroupMixing.lean](SharpWeightedFiniteGroupMixing.lean)
proves the weighted finite group mixing estimate of order n^(1-p),
1<p<2, with the stated bounded-test and integrability hypotheses.
These are ingredients, not a full sharp general-p theorem.

[SharpProbabilityMass.lean](SharpProbabilityMass.lean) identifies the
actual finite squared-error mass M_n and positive target mass C₂ and
proves the quantitative mass convergence. The difference between
the normalized BL norm and the unnormalized norm divided by M_n
is at most |M_n-C₂|/M_n for M_n>0, as proved in
[SharpProbabilityBLComparison.lean](SharpProbabilityBLComparison.lean).
The norm comparison uses suprema, without needing an attaining test.

Each added source passed strict author and separate independent fresh
exact-source replay with standard axioms only and the pinned,
previously checked prerequisite closure.

[SharpWeightedPrefixMixing.lean](SharpWeightedPrefixMixing.lean)
discharges the full-integrability premise for the actual finite
centered-sine Fourier prefix. The sum over its rational-root groups
approximates the tested finite prefix integral at order n^(1-p),
1<p<2, uniformly in frequency cutoff. Independent exact replay passed.
The limiting profile approximation and infinite aggregation remain separate.

[SharpSignedAtomPositive.lean](SharpSignedAtomPositive.lean)
shows positivity of the rational-atom quadratic kernel for every
finite real signed weight sequence: K_N≥S_N²/(N+1)≥0.
It is a pure supporting algebraic lemma, independently replayed;
no infinite signed measure or full generalization is claimed.

[SharpProbabilityBLLimit.lean](SharpProbabilityBLLimit.lean) proves
the exact normalized expectation-test BL rate, with constant
(6−8 log 2)/(π⁴ C₂). [SharpProbabilityMeasures.lean](SharpProbabilityMeasures.lean)
constructs the actual squared-error density law and target atomic
probability law, proves they are probabilities (for the finite law
at every positive finite mass), and identifies their test integrals.
Both exact sources independently strictly replayed.

**[SharpProbabilityMeasureLimit.lean](SharpProbabilityMeasureLimit.lean)**
closes the actual normalized probability-law BL theorem, not just
a formal quotient of the test functionals:
the norm is the supremum of differences of genuine normalized
density and rational-atomic expectations.
Its exact limiting coefficient is (6−8 log 2)/(π⁴ C₂).
All five new probability-normalization modules independently rebuilt
and replayed successfully, with the prior independently checked
sharp BL closure, standard axioms only.

## Arbitrary summable signed Fourier weights

For real weights b_i with Σ|b_i| and Σ|b_i| log(i+1) finite,
write the actual L² tail combination E_n^b(x)=Σ b_i T_n((i+1)x).
The signed grid functional is the absolutely convergent weighted
sum of the gcd rational-grid test averages associated with these
coefficients. The new five-module chain proves the actual signed L²
representative, tested square decomposition, uniform vanishing
of off-diagonal terms after n/log n scaling, and the matching
diagonal upper and cusp-grid lower ingredients. No sign restriction
is imposed on the coefficients. Every listed new source passed
strict exact independent replay with standard axioms only.

**[SharpSignedBLLimit.lean](SharpSignedBLLimit.lean)** joins all of
these ingredients and proves the complete arbitrary-real-weight
sharp BL functional asymptotic with the explicit coefficient

    lim (n/log n) signedBLNorm b n = (Σ b_i²/(i+1))/(4π²).

The coefficient is strictly positive if b is not identically zero.
The target here is the exact absolutely convergent signed grid
functional; an equivalence to a positive atomic measure for all
arbitrary signed b is not claimed by this endpoint.
All six new modules passed independent fresh exact-source strict
Lean replay, standard axioms only, with exact previously
independently verified pair-analysis dependencies.

## Genuine weighted measures and positivity of the signed kernel

[SharpSignedActualMeasure.lean](SharpSignedActualMeasure.lean)
constructs the actual finite nonnegative squared-tail density measure
for all absolutely summable real weights and proves its test integral identity.
[SharpSignedMeasureNonnegative.lean](SharpSignedMeasureNonnegative.lean)
identifies the exact BL functional theorem with an actual pair
of finite positive measures when the weights are coefficientwise
nonnegative, with the same exact coefficient.

[SharpSignedAtomInfinite.lean](SharpSignedAtomInfinite.lean) removes
the finite-prefix restriction in the rational-atom quadratic kernel:
for every absolutely summable real sequence w, the absolutely
convergent sum of w_i w_j/(max(i,j)+1) over all i,j≥0 is nonnegative.
The proof exhausts the product by square prefixes and applies the
prior finite positivity lemma. These sources independently passed
strict exact-source replay with standard axioms only.

[SharpSignedAtomStrictPositive.lean](SharpSignedAtomStrictPositive.lean)
strengthens the infinite kernel conclusion: a nonzero absolutely
summable signed sequence yields a strictly positive kernel value.
[SharpSignedGridGrouping.lean](SharpSignedGridGrouping.lean)
groups the signed rational grid weights by distinct support points
and proves absolute summability of the grouped masses and the
exact equality of the test functionals after regrouping.
Both exact sources independently passed strict replay.

[SharpSignedAtomSquares.lean](SharpSignedAtomSquares.lean)
gives the exact infinite sum-of-squares decomposition of the
max-index kernel, not just an inequality.
[SharpSignedGroupedKernel.lean](SharpSignedGroupedKernel.lean)
identifies each distinct rational-grid atom with half the infinite
kernel of the sparse sequence selected by divisibility by its
reduced denominator. This proves its actual grouped mass is
nonnegative, without assuming coefficientwise positivity.
Both sources passed strict independent exact replay.

**[SharpSignedGroupedMeasure.lean](SharpSignedGroupedMeasure.lean)**
constructs the true nonnegative distinct-rational-grid atomic
measure by grouping all contributions at each rational point before
taking the nonnegative real mass. The grouped kernel has been proved
nonnegative, so no negative weight is dropped or clipped. The measure
is finite, its bounded-test integrals coincide with the signed grid
functional, its individual atom masses are exact, and it has no mass
outside the rational grids. Consequently for arbitrary real signed
absolute and absolute-log summable Fourier weights the genuine
finite squared-tail density measure and genuine positive rational
atomic target measure have the exact bounded-Lipschitz limit
after n/log n scaling, with coefficient Σ b_i²/(i+1)/(4π²).
All five endpoints passed strict independent exact-source replay
with standard axioms only.

## Subquadratic sharp-order interfaces, 1<p<2

The exact signed rational-profile test discrepancy and its finite
prefix aggregate admit uniform order n^(1-p) under the specified
scalar midpoint/profile-envelope premises. The prefix bound is
independent of cutoff. The pure limit transfer passes this bound
to the whole frequency series, without a leftover cutoff loss.
[SharpActualSubquadraticRateDensityBound.lean](SharpActualSubquadraticRateDensityBound.lean)
is the resulting actual full-density rate interface with the
majorant instantiated, retaining the explicitly stated midpoint,
density-prefix bound, and rational-prefix convergence inputs.
All eight new modules passed strict author and independent fresh
exact-source Lean replay, standard axioms only. The three inputs
each have earlier verified theorem endpoints. The new combined
unconditional actual upper wrapper has passed author compilation
only; independent compilation timed out without diagnostics,
so it is not included or claimed here. This is an upper estimate,
not the matching lower or a full exact-rate theorem for 1<p<2.

## Strict atom positivity and positive total mass

[SharpSignedGroupedStrictAtom.lean](SharpSignedGroupedStrictAtom.lean)
proves positivity of a grouped atom at reduced denominator q if
and only if at least one nonzero coefficient is indexed by a
positive multiple of q. In particular the atom at zero is strictly
positive for any nonzero absolutely summable coefficient sequence,
even when signs differ. [SharpSignedGroupedStrict.lean](SharpSignedGroupedStrict.lean)
then proves strict positivity of the actual total mass for nonzero
coefficients. Both exact modules independently replayed strictly,
standard axioms only.

## Lower-rate ingredients for 1<p<2

The actual selected zero rational group gives a positive local
tent-test term of order α^(2−p)n^(1−p).
For the other rational points where the tent test is nonzero,
the denominator exceeds 1/α; the corresponding tested mass
loss is bounded by a constant times α. The new
[SharpActualTentPrefixLower.lean](SharpActualTentPrefixLower.lean)
proves the signed finite prefix tent-test lower estimate
(c_p α^(2−p)−C_p α)n^(1−p) with explicit scalar midpoint and
profile-majorant inputs, uniformly in positive mode cutoff.
All three new sources passed strict independent exact replay.
The whole-frequency matching lower bound is not claimed by
these endpoints.

## General weighted mass and second BL convention

[SharpSignedMassRate.lean](SharpSignedMassRate.lean) proves actual
total mass convergence with quantitative bound
|M_n−C₂|≤4(Σ|b_i|)²/n for n≥2, where C₂ is the actual positive
rational-target total mass. Only absolute summability is needed;
if b is nonzero, M_n is eventually positive.
[SharpSignedProbabilityComparison.lean](SharpSignedProbabilityComparison.lean)
proves the corresponding comparison of normalized expectation
tests and their supremum with the raw norm divided by M_n.
[SharpSignedBLMaxNorm.lean](SharpSignedBLMaxNorm.lean)
proves the arbitrary signed weight functional theorem with the
same exact leading coefficient for the larger alternative
max-budget test unit ball. All three independently strict replayed.

**[SharpSignedMeasureMaxNorm.lean](SharpSignedMeasureMaxNorm.lean)**
joins that alternative max-budget norm to the actual finite
signed-weight density measure and true positive rational atomic
target. The exact genuine measure-distance limit is again
Σ b_i²/(i+1)/(4π²), with no coefficient-sign restriction and
the same absolute/log-moment assumption. Independent strict
exact-source replay complete with standard axioms only.

[SharpSignedProbabilityScalarLimit.lean](SharpSignedProbabilityScalarLimit.lean)
proves the exact normalized expectation-test BL supremum coefficient
(Σ b_i²/(i+1))/(4π² C₂) for nonzero signed absolute/log summable b;
this is the scalar normalized norm of the actual expectations.
The probability measure construction and direct norm wrapper have
passed author Lean compilation; separate exact replays are pending
unless specifically included below.

**[SharpSignedProbabilityBLLimit.lean](SharpSignedProbabilityBLLimit.lean)**
now closes the genuine normalized probability BL norm theorem
for every nonzero signed absolute/log summable coefficient sequence,
using the actual normalized squared-density and grouped positive
rational target measures proved to be probability measures in
[SharpSignedNormalizedMeasures.lean](SharpSignedNormalizedMeasures.lean).
The exact limiting coefficient after n/log n scaling is
Σ b_i²/(i+1)/(4π² C₂), where C₂ is the strictly positive target
total mass. All new normalization endpoints are independently
strictly replayed using standard axioms only.
[SharpSignedGroupedAtomSquares.lean](SharpSignedGroupedAtomSquares.lean)
also identifies the actual measure atom with half the exact
infinite denominator-selected prefix sum-of-squares kernel,
with independent strict verification.

[SharpActualTentLowerViaLimits.lean](SharpActualTentLowerViaLimits.lean)
passes the signed tent lower bound to the actual full frequency
error and atom target via explicit midpoint and prefix-limit
hypotheses, with the scalar profile majorant instantiated.
[SharpTentScaleChoice.lean](SharpTentScaleChoice.lean)
chooses a fixed α∈(0,1] for which the positive term
c_p α^(2−p) dominates the negative error C_p α, for every 1<p<2.
[SharpActualTentFixedScale.lean](SharpActualTentFixedScale.lean)
therefore proves a conditional positive full-frequency signed
test lower rate c n^(1−p).
[SharpActualTentFixedScaleDensityBound.lean](SharpActualTentFixedScaleDensityBound.lean)
replaces the abstract density-prefix limit by the concrete
cutoff-error bound. These four sources passed strict independent
exact-source replay, standard axioms only. The combined
unconditional lower wrapper is not yet verified; the retained
inputs are explicit.

**[SharpActualSubquadraticRateClosed.lean](SharpActualSubquadraticRateClosed.lean)**
discharges all three remaining mathematical inputs of the preceding
actual full-density upper-rate interface. For every real 1<p<2,
n≥2, and periodic bounded Lipschitz test ψ, the actual centered sine
tail error measure tested against ψ differs from its actual rational
atomic target by at most C_p(G+L)n^(1−p). There is no additional
midpoint, finite-prefix density, or atom convergence assumption.
Strict author and independent fresh exact-source replay both
passed with standard axioms only, using an audited 77-source local
closure and previous exact independently checked prerequisites.
The matching unconditional lower is not claimed by this endpoint.

## Compressed denominator-specific atom formula

The previous exact sparse-index square identity can be reindexed to
the positive multiples of any reduced denominator q.
[SharpSignedCompressedKernel.lean](SharpSignedCompressedKernel.lean)
proves this kernel reindexing and absolute subsequence summability;
[SharpSignedCompressedAtom.lean](SharpSignedCompressedAtom.lean)
then obtains the actual compressed square-sum formula. In positive
index convention c_m=b_(m−1), for every reduced p/q in [0,1),

    μ{p/q} = (1/(2q)) Σ_(h≥1) (Σ_(j=1)^h c_(qj))²/[h(h+1)].

[SharpSignedAtomDenominator.lean](SharpSignedAtomDenominator.lean)
proves the formula for every such reduced rational, without a
grid-subtype assumption, and characterizes strict positivity by
nonzero resonance and identical masses at the same reduced
denominator. Only absolute summability is required. All three
exact sources passed strict independent fresh replay, standard
axioms only.

## Normalized tent tests and arbitrary p lower-rate interface

[SharpTentNormalizedBounds.lean](SharpTentNormalizedBounds.lean)
proves the normalized tent test has sup norm at most 1/4 and
Lipschitz constant at most 1/2, so it fits the sum-budget BL unit ball.
[SharpActualTentNormalizedConditional.lean](SharpActualTentNormalizedConditional.lean)
uses that actual test to produce the positive subquadratic lower
rate under the remaining explicit midpoint and limit hypotheses.
[SharpActualTentPrefixLowerParametric.lean](SharpActualTentPrefixLowerParametric.lean)
extends the signed actual finite-prefix lower estimate to arbitrary
real p>1 with an explicit supplied mixing estimate and scalar profile
rate. All three new modules passed strict independent exact replay.
The actual superquadratic mixed estimate and closed lower theorem
remain separate.

[SharpSignedNormalizedAtom.lean](SharpSignedNormalizedAtom.lean)
proves the actual normalized probability atom formula with
the additional denominator C₂ (the positive total target mass)
and strict resonance positivity for nonzero signed weights.
Independent exact-source strict replay passed.

## Superquadratic scalar ingredients

[SharpSuperquadraticCellMass.lean](SharpSuperquadraticCellMass.lean)
proves exact r-power mass for the actual cosine tail on a full nearest
grid cell, equal to the unit-period mass divided by its frequency.
For r>1 this unit-period mass is bounded by an explicit constant
times 1/n. [SharpSuperquadraticYoung.lean](SharpSuperquadraticYoung.lean)
proves the localized scaled Young inequality for the reversed
near/far orientation. These exact sources independently strictly
replayed; actual superquadratic pair and mixed group rate still
require the other proof stages.

## Closed matching actual subquadratic lower and sharp order

[SharpActualSubquadraticLowerClosed.lean](SharpActualSubquadraticLowerClosed.lean)
supersedes the earlier conditional lower status. Its endpoint
SineSquareTail.sharpActualSubquadraticLower shows that for every
real 1<p<2 there exist a fixed scale alpha in (0,1] and c_p>0
such that for every n>=2 with n>=40/alpha,

    E_(p,n)(tentRing_alpha) >= c_p n^(1-p),

where E_(p,n)(psi) is the actual full centered-sine power-error
density test minus the actual rational atomic target test.
No midpoint, cutoff, density-prefix limit, or atom convergence
hypothesis remains. The endpoint uses the unscaled tent witness.
The earlier exact normalizedTentRing_bounds theorem gives
tentRing_alpha/2 sup norm at most 1/4, Lipschitz constant at
most 1/2, and periodicity. By linearity this divided test gives
a sum-budget BL lower bound with positive constant c_p/2.
Together with the independently verified closed upper rate in
SharpActualSubquadraticRateClosed.lean, the sharp order is
Theta(n^(1-p)) for every real 1<p<2. The explicit supremum
assembly is a separate formal wrapper; no exact leading
subquadratic constant or full p>2 result is claimed.

The exact lower source (SHA256 acf9f333ba8aa4dfceb29e3f89c46990f3cf3e84e56d342bd0ccf0031de5ad4e)
passed strict author compilation and separate independent
exact-source replay with standard axioms only (propext,
Classical.choice, Quot.sound). The independent replay reused
earlier exact independently verified prerequisites in an audited
89-source closure; it was not one cold rebuild of every
historical source.

## Actual superquadratic asymmetric pair-cover ingredients

[SharpSuperquadraticCellPointwise.lean](SharpSuperquadraticCellPointwise.lean)
establishes the actual nearer-cell asymmetric product bounds:
the distant mode is controlled by the positive gap at the cell
center, and the reversed high/low-power orientation uses the
previous localized Young inequality.
[SharpSuperquadraticCellIntegral.lean](SharpSuperquadraticCellIntegral.lean)
integrates these bounds on each nearer internal cell, using the
exact cell and whole-period moments.
[SharpSuperquadraticPairGlobal.lean](SharpSuperquadraticPairGlobal.lean)
covers the actual distinct-selected-root set for coprime frequencies
by the two families of nearer internal cells, allowing harmless
overlap because the density is nonnegative. For pair exponent
r>1 (corresponding to p=r+1>2), the resulting integrated
asymmetric mixed density is bounded by the explicit two finite
reciprocal-gap sums in highPairDensity_integral_cover.

The three exact new sources passed separate strict author and
independent exact-source replay with standard axioms only.
Earlier exactly verified cell-mass, Young and actual selector
prerequisites were reused. The global weighted O(1/n) mixing
and closed p>2 convergence theorem remain separate.

[SharpSuperquadraticPairBound.lean](SharpSuperquadraticPairBound.lean)
then evaluates the finite residue reciprocal-gap bounds and folds
exactly by gcd, to obtain the actual selected noncommon-pair bound
for arbitrary positive frequencies m,l and every r>1:

    n integral_(distinct selected roots) |T_n(mx)|^r |T_n(lx)| dx
      <= V_r(n) [2(1+log m)+4 l^(1-1/r)(1+log l)],

where V_r(n) is the scalar r-power tail moment (previously bounded
by C_r/n). The frequency power exponent 1-1/r is strictly below
one, so this form is appropriate for summation against reciprocal-
square Fourier weights. The endpoint superSelectedDensity_integral
and interval integrability passed separate strict independent
exact-source replay with standard axioms only. The complete
weighted mixing aggregate and closed p>2 upper remain separate.


## Actual superquadratic finite-prefix weighted mixing

For every real p>2, the nearest-root nonlinear mixing error between the
actual centered-sine finite-frequency prefix and its rational-root grouped
powers, tested against any bounded measurable function, has an O(G/n)
bound uniform in the frequency cutoff (G is the test sup bound).
The proof integrates the noncommon-root asymmetric pair estimate and
sums the actual reciprocal-square coefficients with power-log moments.
The [actual weighted endpoint](SharpActualSuperquadraticWeightedMixing.lean)
SHA-256 10c1eec819fcf82fca2e3547af1f6a520387f24061bf6a92162ae70ab615ab26
has no additional analytic premise beyond the displayed hypotheses.
The six new exact sources (see SHA256SUMS and replay.sh) passed strict
source-first independent replay, reusing public exact prerequisite
artifacts from the cold author compilation, but rebuilding all six new
modules. Only standard axioms were printed; logs are in superquad-review/.
The all-frequency comparison to the actual atomic limit, matching lower
bound and normalized theorem remain separate. AI assistance was used.


## Sharp actual superquadratic tested rate, both directions

For every real p>2 and n≥2, the actual centered sine p-error density
n|centeredSine(n,x)−rateLimit(x)|^p and the actual rational atomic target
have tested discrepancy at most C_p(G+L)/n for any measurable real
period-one ψ with sup bound G and Lipschitz bound L. The complete
[unconditional upper endpoint](SharpActualSuperquadraticRateClosed.lean)
SHA-256 36ec1d31048162710beac2d8c8b5e457d869203d67e745a0d914378ee9a8bb46
discharges all earlier midpoint, density and prefix-limit premises.
The [matching moving-ring lower](MovingRingActualLower.lean)
SHA-256 162217f57764626cc22187bdbb008dbb96185cfdd0398d97e880464d6f39d9fa
proves for every p>1 an eventually valid signed discrepancy ≥c_p/n
with an explicitly admissible varying periodic test (sup≤1/4, Lip≤1/2).
Together these establish the sharp Θ(1/n) raw bounded-Lipschitz tested
order for p>2. The test supremum wrapper and probability normalization
are separate, and no exact leading coefficient for p>2 is asserted.

The six upper additions and five lower additions strictly passed author
and independent exact-source replay with only standard axioms. Upper
closure: 87 sources (75 exact public prerequisites, 12 new across the
previous and current releases), all 12 new modules independently freshly
compiled with public source-identical prerequisite artifacts from strict
compilations. Lower closure: 31 sources, 26 exact public prerequisites
reused and the five new joined/final modules independently freshly
compiled. The narrow midpoint module extracts the corresponding exact
public argument from AdaptiveActualLocalTest.lean, with namespace/import
isolation; no new midpoint result claimed. Logs in superquad-closed-review/.
No independently cold full closure claim. AI assistance used; proof prose
CC BY 4.0, Lean MIT. No priority or journal acceptance claim.


## Genuine raw and normalized probability measures: sharp BL norm, p>2

[MovingRingActualProbabilityMeasures.lean](MovingRingActualProbabilityMeasures.lean)
constructs the actual finite density measure using withDensity, and the exact
countable rational atomic measure as a weighted sum of Dirac laws. It proves
their total masses and the actual normalized probability laws, together with
integral identities for the original normalized expectation functionals.

[MovingRingActualRawSharpBL.lean](MovingRingActualRawSharpBL.lean)
(SHA-256 66e16a2a4a752599785198a402a4808241beeeb6ab0852c3dc4b5d1dec7dd2aa)
and [MovingRingNormalizedSharpBL.lean](MovingRingNormalizedSharpBL.lean)
(SHA-256 ff27945d01b93bdd0f7d0260cd7140d7b4703986ba00e6d97238c3c656e99ef4)
prove direct nonempty bounded Lipschitz-test supremum distances of the genuine
actual raw finite and normalized probability measures have sharp order Θ_p(1/n)
for every real p>2, under both the sum and max BL conventions. Probability
normalization is eventual; all needed positivity, integrability and mass
bounds are proved. No exact leading coefficient for the multi-frequency p>2
case is asserted. The separate actual raw sum-budget test-functional supremum
is [SharpActualSuperquadraticBLTwoSided.lean](SharpActualSuperquadraticBLTwoSided.lean).

All seven new exact modules passed strict author and independent source-first
fresh replays, using only standard axioms. Final union raw closure 98 sources;
normalized 97. Reviewer reused exact source-matched previously independently
compiled upper and lower prerequisites, and freshly built each new endpoint.
Not a separate cold replay of every dependency. Exact logs in
superquad-measure-review/. No claim to solve all local-extrema questions in
Steinerberger §61, no priority claim. AI assistance used.


## Subquadratic genuine measure norm, 1<p<2

The actual normalized and raw periodic BL distances have two-sided order Θ(n^(1−p)), for every real 1<p<2, under both sum and max budgets. [Normalized endpoint](MovingRingNormalizedSubquadraticBL.lean) SHA-256 e2e1ef5cc6ff9d6f7c9cd72fae0eb6ed6a7f5d6ce7371e23a4083010cb741c80; [raw endpoint](MovingRingActualRawSubquadraticBL.lean) SHA-256 82ec6a674384b1e04cc5ce77cb9c5b90fe3ab633f3ddd985cfc5e443becf6a0c. Five exact new sources passed strict author and independent source-first replay; 121-source combined closure, exact previously compiled public prerequisites reused (not a cold full closure). Details and independent logs in subquad-measure-review/. No exact leading coefficient claimed. AI assistance used.


## Single-frequency exact first-order mass correction, p>2

[OneModeActualCircleMass.lean](OneModeActualCircleMass.lean), SHA-256 8bab70bedf7c3d576412d463c8901b8ed12ebf6403cdce4550abe9fb380ac6a9, proves for every real p>2 that n(n∫₀¹|E_n(x)|^p dx−C_p)→−C_p/2, where E_n is the actual one-mode cosine tail and C_p is the integral of the actual rescaled signed profile to absolute power p. [SingleModeActualFirstMoment.lean](SingleModeActualFirstMoment.lean) proves the actual microscopic weighted first absolute moment is integrable and converges. The separately verified abstract BL norm assembly handles norm algebra under scalar hypotheses, not yet the complete actual exact BL theorem. All 13 exact new sources passed strict author and independent source-first replay (standard axioms only); previously compiled exact prereqs reused. See one-mode-review/. No full multi-frequency exact constant claimed, no priority claim.


## Actual single-mode sharp max-BL leading constant

[OneModeActualMaxBLLimit.lean](OneModeActualMaxBLLimit.lean), SHA-256 b7bdf2ddf07769ccc55cfda17102008cab1ce74524437f157ccc21aa0eb82cd8, proves for every real p>2, actual m=1 cosine-tail density and atomic target at the origin, direct maximum-budget periodic bounded-Lipschitz test supremum D_n, that nD_n→C_p/2+A_p, where C_p=∫|P|^p and A_p=∫|y||P|^p are the actual profile integrals. The mass is eventually below its positive limit and the exact finite supremum is attained by circleGap−1. All three additional modules passed strict author and independent exact-source replay. This is the raw single-mode max-budget theorem, not the normalized or sum-budget or original full multi-frequency precise constant. The sharp multi-frequency rates are established separately above.


## All four actual single-frequency sharp BL constants

For every real p>2 and the actual single-frequency cosine-tail density and atomic target, n times the direct periodic bounded-Lipschitz-test supremum tends to C_p/2+A_p (raw max budget), max(C_p/2,A_p) (raw sum budget), and A_p/C_p (probability-normalized, either budget). C_p>0 is the profile integral to absolute power p; A_p is its actual first absolute moment. [Raw sum](OneModeActualSumBL.lean), [normalized max](OneModeActualNormalizedMaxBL.lean), [normalized sum](OneModeActualNormalizedSumBL.lean); the clipped first moment limit is proved separately. All four new exact modules passed strict author and independently fresh source-first replay, standard Lean axioms only. Single mode m=1; no general multi-frequency leading constant claim. The original full-frequency sharp rates were independently established separately. AI assistance used.


## R25 actual fixed-frequency measures, critical moment, and rational phase

[OneModeFrequencyMeasures.lean](OneModeFrequencyMeasures.lean), SHA-256 5d89a7130e54afbd2b46e06fec68a33e9b3e05f821b5f06547c0ed0404abf7ac, proves for every fixed positive integer m and real p>2 the actual withDensity finite measure and equally weighted m-root atomic law, and their eventual probability normalizations, have exact periodic BL limits nD_n = C_p/2+A_p/m (raw max), max(C_p/2,A_p/m) (raw sum), and A_p/(m C_p) (normalized both), in the limit. Here C_p>0 and A_p are actual profile mass and first moment. Not an arbitrary mixture or unrestricted real-line BL result.

[CriticalCircleLogMoment.lean](CriticalCircleLogMoment.lean), SHA-256 acc5215957a37e1f0a8d4db1ff03c82dc54b0147a3d4ad8e8d93b44a7220ec75, proves the actual p=2 critical one-mode microscopic first moment: n²∫_{−1/2}^{1/2}|x||E_n(x)|² dx/log n→1/(4π²), with a uniform O(1) remainder after subtracting log(n/4)/(4π²). The actual profile far-field second-order and critical logarithmic integral are verified. A full exact BL coefficient is developed separately.

[ActualFiniteRationalPhase.lean](ActualFiniteRationalPhase.lean) gives actual finite weighted Fourier-mode first-order pointwise expansion along fixed rational arithmetic progressions for all nonzero microscopic coordinates. [ActualFiniteQuarticPhase.lean](ActualFiniteQuarticPhase.lean) gives the actual quartic pointwise version; [FiniteResonantMassP4.lean](FiniteResonantMassP4.lean) proves actual finite resonant ∫H³R=∫H⁴/4. [PositiveBandTriple.lean](PositiveBandTriple.lean) and [ActualBandProfile.lean](ActualBandProfile.lean) provide positive finite Fourier band triple integral and actual finite band profile identification. These are ingredients only; the full infinite-frequency exact profinite coefficient and oscillation are not yet Lean-formalized. All fourteen new exact sources passed strict author and independent fresh source-first replay using only standard axioms; exact previous prereqs reused. See r25-review/ and one-mode-review/. AI assisted research.


## Exact actual critical single-mode BL constants

[CriticalSumBLLimit.lean](CriticalSumBLLimit.lean), SHA-256 e416fb036065bfd17c6dc9410004327dd3e4b1d77711449a3ba77802ec62b347, completes the actual one-mode (m=1, p=2) direct periodic BL test-supremum limits (n/log n)D_n→1/(4π²) for both raw budgets and →1/(2π²) for both normalized budgets. [CriticalMassExact.lean](CriticalMassExact.lean) establishes actual finite square-tail mass via L² and actual profile mass C₂=1/2. [CriticalMaxBLLimit.lean](CriticalMaxBLLimit.lean) and [CriticalNormalizedMaxBL.lean](CriticalNormalizedMaxBL.lean) prove max-budget limits. The clipped first moment shares the exact logarithmic leading constant. This is the one actual cosine mode at the critical exponent; no full multi-frequency exact coefficient asserted.

Additional multi-frequency proof ingredients: [PositiveBandMonotone.lean](PositiveBandMonotone.lean) uniform Fourier band positivity; [ActualBandCubicLimit.lean](ActualBandCubicLimit.lean) actual profile cubic DCT; [ActualBandCosTransform.lean](ActualBandCosTransform.lean) the actual finite cosine transform; [ActualBandInverseTransfer.lean](ActualBandInverseTransfer.lean) strict positivity transfer *conditional* on the finite-band inversion identity, which is not yet formalized. Nine new exact sources passed independent and author strict compilation with standard axioms. No cold entire dependency closure claim; exact public prereqs reused. See r25-review/.


## Finite-root LP and conditional analytic-to-BL limit interface

[FiniteModeCircleExtension.lean](FiniteModeCircleExtension.lean) characterizes bounded periodic Lipschitz traces on a finite set and gives a constructive clipped cone extension. [FiniteModeCuspOptimization.lean](FiniteModeCuspOptimization.lean) supplies strictification and simultaneous local cusps for near-optimal signed objective. [FiniteModeLPAttainment.lean](FiniteModeLPAttainment.lean) proves the compact feasible-set maximum is attained, either budget. [FiniteModeBLLimitAssembly.lean](FiniteModeBLLimitAssembly.lean), [FiniteModeCellMeasureTransfer.lean](FiniteModeCellMeasureTransfer.lean), and [FiniteModeCellPerturbation.lean](FiniteModeCellPerturbation.lean) prove an exact finite-root LP limit for already-scaled discrepancies when explicit actual local-mass, first-moment, weighted exterior-tail and uniform remainder limits hold. These are conditional abstract limit theorems, NOT a verification that the original all-frequency Fourier model satisfies the analytic hypotheses. All six new exact modules passed independent and author strict replay; 57 recursive source hashes matched earlier prerequisites and fresh modules. Standard axioms only. AI assistance used.


## R26 exact critical arbitrary frequency, actual finite local correction and band positivity

[CriticalFrequencyMeasures.lean](CriticalFrequencyMeasures.lean), SHA-256 40b2ded922aa236c7ff9744d5e0519163dca2723a62ce506ea7d55e09bf1be43, proves for every fixed positive integer m at p=2, the actual periodic finite density and m-root atomic measure have nD_n/log n→1/(4π²m) for both raw max and sum budgets, and →1/(2π²m) for both probability-normalized budgets; the normalized actual objects are true probabilities eventually. This completes the pure-frequency critical case, NOT the original all-frequency exact coefficient. [CriticalSeriesConstant.lean](CriticalSeriesConstant.lean) evaluates the actual diagonal candidate series Σ a_m²/(4π²m) exactly as (6−8 log 2)/π⁴; the identity alone does not establish the full-frequency BL limit.

[ActualFiniteModePhysicalCell.lean](ActualFiniteModePhysicalCell.lean) SHA-256 473f503a708eefa803828d9e68914416ae080a1d81bb4766948506f42729dcc6 proves actual local first mass correction, first absolute moment and every fixed exterior weighted tail vanishing along rational progression n=Qk+j for arbitrary finite positive frequencies and arbitrary signed weights, every real p>2. The center h/Q and explicit safe radius are part of the actual theorem. [ActualFiniteModeMassMoment.lean](ActualFiniteModeMassMoment.lean) and generic scalar dominated-convergence prerequisites discharge the local analytic bounds. The whole circle partition and limiting LP transfer remain separate at this checkpoint.

[ActualBandFourierInverse.lean](ActualBandFourierInverse.lean) SHA-256 21f1fa9d3179c36a056cff096be16f915698c87cd73a9e789f3fe8d7a534f386 proves exact finite-band inversion and unconditional strict positivity of ∫(-P(a y))³ cos(2π ξy) for every positive integer a and real ξ, using the actual microscopic profile P and complex triple convolution. The previously stated conditional inversion premise is discharged in this pure-dilation case. Arbitrary weighted full-profile positivity and full-frequency exact oscillation are separate.

All fourteen new exact source modules passed strict author and independent source-first compilation; all reported axioms standard. Exact previously compiled prior artifacts reused, no full cold replay claim. Review logs in r26-review/. AI assistance used.


## R26 actual complete finite-mixed-mode raw and normalized BL LP limits

[ActualFiniteModeGlobalBL.lean](ActualFiniteModeGlobalBL.lean) SHA-256 ca7e2f212d7955f25f5445ab69d7627942e0be3de15aefd3869f35ec8fb176ab proves the exact subsequential limit of the actual finite weighted cosine Fourier tail circle BL discrepancy multiplied by n, along n=Qk+j (Q positive common multiple of all supported frequencies). Every real p>2 and arbitrary finite signed real coefficients, both sum and max budgets. The limiting finite attained LP uses actual local phase correction and first absolute moment. Actual shifted period grid decomposition and uniform remainder O(n^(2−p)) are proved; no abstract analytical premise remains. [ActualFiniteModeNormalizedBL.lean](ActualFiniteModeNormalizedBL.lean) gives actual normalized LP limit with corrected mass and normalized first moments. [ActualFiniteModeAtomPositivity.lean](ActualFiniteModeAtomPositivity.lean) SHA-256 10892d5054c9a3ea8626751f9fdcc817a39ac176ecb8895bd7f630060024910c discharges positive total target mass for every finite nonzero real-coefficient sum. This is an unconditional finite-mode result (normalization requires natural nontriviality), not the full infinite Fourier series.

**[ActualQuarticFiniteOscillation.lean](ActualQuarticFiniteOscillation.lean)** SHA-256 1e04ce6afd75fad76f2aa7039357a130e7ca4f797ec887c2c10b35da9fed3907 proves the actual finite raw max-BL coefficient has no real limit at p=4 for arbitrary finite nonnegative supported weights with modes 1 and 2 positive (and concrete two-mode case). It compares residue 0 and Q−1 for even common multiple Q=2d, with strictly positive integrated local correction gap already verified via actual mixed cubic Fourier positivity. The gap is uniform over finite positive sets containing fixed first two weights. Infinite-frequency transfer is still separate. Actual band/cubic mixed positivity holds for every real ξ and arbitrary positive integer dilations; arbitrary finite nonnegative profile combinations proved, with exact signed integrated quartic residue corrections.

Additional alternative critical p=2 reusable proof ingredients: [CriticalActualCutoffIdentity.lean](CriticalActualCutoffIdentity.lean) and [CriticalSupCutoff.lean](CriticalSupCutoff.lean) actual uniform scaled pair and direct BL supremum cutoff; [CriticalFullLimitTransfer.lean](CriticalFullLimitTransfer.lean) conditional exact limit transfer from finite-prefix limits. The original exact critical all-frequency limit was already proved in this repository (SharpBLLimitClosed and SharpBLMaxNorm); these are alternative proof infrastructure, not a new resolution of that previously established result. [CriticalOscillatoryAC.lean](CriticalOscillatoryAC.lean), [CriticalAmplitudeProduct.lean](CriticalAmplitudeProduct.lean), [CriticalInverseSineAmplitude.lean](CriticalInverseSineAmplitude.lean), [CriticalAbelGlobal.lean](CriticalAbelGlobal.lean) prove actual global scalar Abel bound and oscillatory critical inverse-sine amplitude estimates under explicit local sine lower bounds; full alternative local partition assembly is not claimed. All 26 new exact sources passed strict author and independent source-first compilation, only standard axioms. Previously compiled exact source-matched dependencies reused. AI-assisted research, no claim of full cold entire closure or priority.


**[ActualFiniteModeGlobalMeasures.lean](ActualFiniteModeGlobalMeasures.lean)** SHA-256 797a16575f9dcbddc6feee581d54031d92b25c1dd1ce7aef3852d0387495da99 completes genuine actual circle finite measures (actual n-density withDensity on (0,1] and true finite weighted Dirac law). Normalized source and target are genuine probability measures eventually for nontrivial finite signed coefficients. Exact periodic measure BL sSup identities and n-scaled finite-mode LP limits for both raw/normalized and both test budgets, every p>2, n=Qk+j. The new exact module passed author and independent source-first strict replay, only standard axioms; 73 recursive source closure matches checked. No claim for infinite support, nor unrestricted real-line test metric.


## R26 quartic all-frequency cutoff ingredients

[QuarticTupleMixingBound.lean](QuarticTupleMixingBound.lean) proves actual noncommon-root ordered tuple product integrated with n² scaling dominated by the sum of fixed pair frequency weights. [QuarticLocalTupleBounds.lean](QuarticLocalTupleBounds.lean) and [QuarticLocalTupleIntegral.lean](QuarticLocalTupleIntegral.lean) prove a uniform local tuple profile/test discrepancy ≤C/n on the full microscopic real line, under the explicit scalar midpoint hypothesis, with the omitted atom-profile tail included. [QuarticTupleCommonGeometry.lean](QuarticTupleCommonGeometry.lean) identifies exact common-root grid intersection, bounds its cardinality and gives actual full-circle tuple partition into common local and noncommon remainder. All four new exact modules passed strict author and independent fresh source-first replay, standard axioms only. The periodic transport of each local term, full weighted infinite tuple sum and uniform n-scaled cutoff still require assembly. Do not treat these as a complete infinite-frequency oscillation theorem.


[QuarticTupleTransport.lean](QuarticTupleTransport.lean) verifies periodic transport of selected actual tuple cell to the full microscopic line. [QuarticTupleCommonError.lean](QuarticTupleCommonError.lean) verifies per-root actual common quartet tested mismatch ≤C/n, with explicit scalar midpoint premise. Both exact new sources passed strict author and independent source-first Lean compilation with standard axioms. Remaining global weighted tuple expansion and cutoff transfer; not yet the infinite-frequency oscillation theorem.


## R27: complete original infinite-frequency quartic oscillation (2026-12-24)

For the actual centered sine harmonic error E_n, let μ_n=n|E_n|⁴ dx on the period-one interval and ν the actual countable rational atom limit. [QuarticCanonicalAtomBridge.lean](QuarticCanonicalAtomBridge.lean) proves unconditionally that **n times the raw maximum-budget bounded-Lipschitz distance between μ_n and ν does not have a finite real limit**. This is the genuine full infinite-frequency original sine measure, not a two-mode or fixed finite-frequency surrogate. The maximum budget is |ψ|≤1 and Lip ψ≤1 for continuous real period-one tests. Exact final SHA-256 3a2dfad8e35b6d4e24005a0bb5b0cadbb9c7c26e003734390d1ccdf93a895e39.

The stronger [QuarticOriginalProgressionGap.lean](QuarticOriginalProgressionGap.lean) proves there exists a fixed positive integer Q and an explicit positive constant δ₄ (in the original Fourier coefficients) for which, eventually as k tends to infinity, the scaled actual distance at n=Qk exceeds the scaled actual distance at n=Qk+Q−1 by at least δ₄/2. In particular a positive arithmetic oscillation survives the entire infinite Fourier series. Exact SHA-256 35c790eaf822bba0fff7534436c7397124114687b4fcaad610c9b93ac4116290.

Proof structure: actual global tested ordered-quartet error, summable coefficient-weighted majorant, full density and rational atom tuple expansions, uniform n-scaled cutoff for all n≥2, finite canonical atom identity by weak-limit uniqueness, and quantitative fixed-progression transfer. [ActualQuarticUnconditionalCutoff.lean](ActualQuarticUnconditionalCutoff.lean) is the actual unconditional uniform tested cutoff. [ActualQuarticBLNormCutoff.lean](ActualQuarticBLNormCutoff.lean) gives the uniform raw norm cutoff for both BL budget conventions; the full no-limit theorem here is only for the **raw max budget**, not raw sum budget or normalized probability distances. No claim for arbitrary real p>2 or irrational extinction.

All 16 new modules passed strict author and independent source-first delta replay with standard axioms only. The exact 190-source closure is recorded under [review-r27](review-r27/README.md), matched against public package checksums plus reproducible joined source. No claim of fresh whole-repository cold replay or human peer review.


### Honest factorial subsequence limits and actual normalized cutoff

[QuarticFactorialLimitTransfer.lean](QuarticFactorialLimitTransfer.lean) strengthens the actual raw max-BL oscillation: both nD_n sequences along n=2k! and n=2k!−1 converge to finite real numbers A and B, with A−B≥δ₄>0. The common cutoff limits along factorial residues are transferred by a direct Cauchy argument using uniform approximation, not merely a failure of convergence. Exact SHA-256 968ee7b6728b4763731d7e7e0c5d37617716300b3e0aaebaebc9279f5f306c6e.

[ActualQuarticNormalizedProbability.lean](ActualQuarticNormalizedProbability.lean), with [ActualQuarticNormalizedCutoff.lean](ActualQuarticNormalizedCutoff.lean), proves uniform n-scaled tested discrepancy approximation of the actual normalized p4 probability measures by the corresponding finite prefix. All sufficiently large n,M, every continuous periodic unit BL test, errors controlled by a vanishing tail and strictly positive mass denominators. Genuine full probability expectation identity and canonical normalized finite expression are proved. This does **not** assert convergence or nonconvergence of the normalized BL coefficient. Exact SHA-256 c2c7d7863d7e9cb1bc3f2592bd9d9ec4a909a1fb6d532a018af80e85dfbcd9c9.

Five more exact modules independently strict replayed. See [R27 verification](review-r27/README.md).


### R28 verified compatible residue arithmetic

[QuarticCompatibleResidues.lean](QuarticCompatibleResidues.lean) proves any divergent natural-number sequence with eventually stable residue modulo a positive integer inherits the corresponding progression limit, and constructs explicit divergent representatives for all coherent assignments over the 2M! grids. This is an independently strictly checked support module, not yet the full infinite-series cluster-set or continuous limit-map theorem. SHA-256 5e750c5d4bef06c7ee2d0352a728f0916d41fc7f2567fd46216722527f8ba315; [neutral replay](review-r28/QuarticCompatibleResidues.neutral.log).


## R29 complete raw sum oscillation, normalized factorial equality, and raw profinite cluster sets

- [QuarticOriginalSumOscillation.lean](QuarticOriginalSumOscillation.lean) proves the **actual original full infinite p=4 raw sum-budget** (‖ψ‖∞+Lip ψ≤1) scaled BL distance has distinct finite limits along n=2k! and n=2k!−1, with explicit uniform positive residue separation, hence no finite full-sequence limit. This complements, not substitutes for, the previous raw max-budget theorem. SHA-256 36376cc84a7a9962f8d8e14617666e3c6e5fc7d878905bdf82f31a4bb6383e5c.
- [ActualQuarticNormalizedFactorialComplete.lean](ActualQuarticNormalizedFactorialComplete.lean) proves the **actual normalized probability-measure** scaled BL distances along the very same two factorial subsequences have the **same finite limit**, separately for each budget convention. It gives actual norm cutoff and finite residue LP convergence. This is a contrast with raw oscillation, not a claim of global normalized sequence convergence or nonconvergence, nor equality between the two budget conventions. SHA-256 933c057bdf6a8651e525905a2e32a9c5b70eb8ce4817afd1d791beab47bf5148.
- [QuarticProfiniteLimitMap.lean](QuarticProfiniteLimitMap.lean) and [QuarticSumProfiniteClusterMap.lean](QuarticSumProfiniteClusterMap.lean) prove **all finite subsequential limits** of the genuine original raw max and raw sum scaled distance are exactly the images of continuous maps from the compact set of coherent residue assignments on the grids 2M!, respectively. Every compatible assignment is realized by explicit divergent natural numbers. The full compact cluster sets are characterized, not merely two separated limits. [Max extrema](QuarticProfiniteExtrema.lean) and [Sum extrema](QuarticSumProfiniteExtrema.lean) prove minima/maxima exist and finite LP extrema approximate them with the same vanishing tail. No assertion of an interval, injectivity, exact numeric extrema values or normalized cluster sets.

All 19 added sources (including previously independently checked support modules needed by the raw sum chain) passed strict author and separate independent source-first compilation with standard axioms only. Full raw sum and normalized closure manifests each contain 199 exact sources and match the previous public package checksums plus newly added sources and the reconstructed joined source. The max and sum profinite modules reuse exact independently replayed imports. See [R29 verification](review-r29/README.md). No whole repository fresh cold-build claim; no human peer-review claim.


### R29: exact raw extremal limits

[QuarticActualExtremaLimit.lean](QuarticActualExtremaLimit.lean) links the genuine infinite raw quartic max and sum bounded-Lipschitz distances to their actual liminf and limsup. Both are attained by honest divergent natural-number subsequences. For every finite cutoff M the two finite LP extrema approximate the corresponding limits with the explicit vanishing majorant tail; for every positive slack, all sufficiently large n are bounded between the two finite extrema up to that tail and slack. These statements need no normalized measure assumption. [Strict independent review](review-r29/raw-extrema.md).

[QuarticRawClusterApproximation.lean](QuarticRawClusterApproximation.lean) gives the mutual finite residue LP set approximation for the entire original raw cluster set (both budget conventions), its containment between actual liminf and limsup, and a strictly positive explicit width lower bound. The existing cutoff controls both directions. No numerical exact extrema or interval claim. Strict independently verified third module (same 210-source exact closure).

[QuarticNormalizedProfiniteClusterMap.lean](QuarticNormalizedProfiniteClusterMap.lean) extends the full cluster characterization to the actual normalized probability measures, both BL conventions: all stabilized factorial residues yield a finite limit, exactly all cluster values arise in this way, and the coherent-residue map is continuous with compact image and uniform cutoff error. Six standard-axiom endpoints independently strict replayed, 202-source exact closure. No global oscillation or convergence claim. [Replay log](review-r29/normalized-map-neutral.log).


### Normalized extrema and all fixed nonnegative shifts

[QuarticNormalizedProfiniteExtrema.lean](QuarticNormalizedProfiniteExtrema.lean) proves that the genuine normalized p4 probability cluster image has attained extrema, with the same vanishing tail error for the finite grid extrema for both BL conventions. [ActualQuarticNormalizedGeneralSymmetry.lean](ActualQuarticNormalizedGeneralSymmetry.lean) proves exact equality for arbitrary complementary finite-grid normalized LP residues. [ActualQuarticNormalizedShiftTransfer.lean](ActualQuarticNormalizedShiftTransfer.lean) proves true finite BL limits along n=2k!+j for every fixed j≥0 and transfers any uniform eventual positive separation of finite LP limits to actual distinct limits and no-limit. The latter separation is a premise; these results do not establish that the normalized full sequence converges or fails to converge. Three exact independently strict replayed modules, [review](review-r30/normalized-extrema-and-shifts.md).


### Quantitative raw cutoff and normalized-gap support

[QuarticCutoffPolynomialRate.lean](QuarticCutoffPolynomialRate.lean) gives the actual raw quartet-majorant tail bound C/(M+1)^(1/4) for every natural cutoff, with a specified summable envelope; no optimality of the polynomial exponent is asserted. The eight [normalized gap support modules](review-r30/normalized-gap-support.md) formalize local cosine-profile bounds, exact finite q2/q3 box integer certificates, a generic one-box integral lower bound, phase inequalities, and conditional scalar gap algebra. The complete analytic link from the integer certificates and normalized finite LP is not asserted by these modules. All nine exact modules independently compiled strictly, with only standard axioms (or none for the integer endpoints). No claim of normalized global convergence or nonconvergence here.

### Quartic empirical averages, extrema and reflection

For the actual raw and normalized probability quartic scaled BL distances, both BL conventions, [QuarticEmpiricalActual.lean](QuarticEmpiricalActual.lean) establishes convergence of the Cesàro average of every fixed real Lipschitz test to a finite limit, with error bounded by its Lipschitz constant times the corresponding cutoff tail when approximated by finite residue means. This is an empirical averaging theorem, not pointwise convergence or a formalized Haar probability-law pushforward. [QuarticNormalizedActualExtrema.lean](QuarticNormalizedActualExtrema.lean) proves that genuine normalized liminf and limsup are attained and gives finite-residue approximation of these and the full cluster set. [ActualQuarticNormalizedComplementTransfer.lean](ActualQuarticNormalizedComplementTransfer.lean) proves equal finite limits along 2k!+j and 2k!−1−j for every fixed natural j, for each normalized BL budget separately. [QuarticPolynomialClusterRate.lean](QuarticPolynomialClusterRate.lean) gives O(M^(-1/4)) finite-grid and extrema approximation for the raw cluster sets. All six exact source files independently strictly replayed. [Scope and evidence](review-r31-empirical/README.md).

**Profinite shadowing and positive empirical recurrence.** [QuarticActualProfiniteShadowing.lean](QuarticActualProfiniteShadowing.lean) proves that each actual raw or normalized quartic scaled BL sequence differs by o(1) from its corresponding coherent-residue map evaluated at the integer index. Each neighborhood of every actual cluster value contains the entire sufficiently late part of some fixed nonempty residue class modulo Q_M. [QuarticActualRecurrenceDensity.lean](QuarticActualRecurrenceDensity.lean) strengthens this to an eventual empirical visit fraction at least 1/(2Q_M)>0, for both raw and normalized budgets. This does not assert an exact overall visit density or normalized nonconvergence. Four new modules independently strict Lean replayed; [verification](review-r31-recurrence/README.md).

### Joint quartic empirical statistics and full reciprocal-profile cubic bounds

[QuarticActualJointCesaro.lean](QuarticActualJointCesaro.lean) proves simultaneous limiting Cesàro statistics for all four actual distance coefficients (raw and normalized, max and sum BL), tested by any globally Lipschitz function of the four coordinates in sum distance. All coordinates share the same residue j; the finite-grid mean error is at most K times the sum of the four cutoff tails. This is not a product-law assertion.

The [full Q3]( NormalizedQuarticFullCubicQ3.lean) and [full Q2]( NormalizedQuarticFullCubicQ2.lean) native reciprocal-profile results establish nonnegative full cubic cosine coefficients and explicit unconditional lower bounds J₂(1/2)≥1/10, J₃(1/3), J₃(2/3)≥1/3 for the precise normalized reciprocal weights in the files. Exact finite integer-box certificate integration, weight normalization and dominated passage to the full profile are independently strict verified. The remaining connection to the actual original resonant scaling, total variation/KR comparison and final normalized BL oscillation is not claimed by these modules. Eighteen new exact sources dual verified; [scope and replay](review-r31-joint-cubic/README.md).

**Genuine empirical probability weak limits.** [ActualQuarticEmpiricalWeak.lean](ActualQuarticEmpiricalWeak.lean) proves existence of a genuine real ProbabilityMeasure weak limit for each of the four actual empirical distributions (raw/normalized × max/sum BL): the equal-weight law of the first N actual coefficient values, with multiplicity. Bounded Lipschitz average convergence plus compact support give weak convergence, hence bounded continuous tests converge. The precise Haar pushforward identification and full joint probability law remain classical paper results, not these Lean endpoints.

**Actual resonant cubic coefficient scaling.** [NormalizedQuarticActualResonantLink.lean](NormalizedQuarticActualResonantLink.lean) identifies the reciprocal weight mass exactly with the actual Fourier sum and scales the cubic cosine integral to the actual unnormalized resonant profile with factor W_q³/q. The actual lower bounds for q2 and q3 are W₂³/20 and W₃³/9 (m=1,2), respectively. No final normalized BL separation is asserted until the transport and mass comparison are assembled. Four new exact source targets dual strict replayed; [scope](review-r31-weak-law/README.md).

**Exact support of the genuine empirical probability limit.** For each of the four scalar cases (raw/normalized × max/sum BL), [QuarticEmpiricalSupportEquality.lean](QuarticEmpiricalSupportEquality.lean) proves that the support of the actual weak limiting empirical probability measure equals the full actual cluster set. Every cluster point receives positive mass in every neighborhood, and asymptotic shadowing prevents mass outside that compact cluster set. This is a genuine probability measure result; no Haar identification, joint vector support theorem, or additional normalized oscillation is claimed here.

**Sharper finite-residue approximation.** [QuarticSharpProductTail.lean](QuarticSharpProductTail.lean) bounds the explicit frequency cutoff error by a constant times (M+1)^(-1/3)(13+4 log(M+1)), improving the earlier inverse-quarter polynomial estimate. [QuarticSharpClusterRate.lean](QuarticSharpClusterRate.lean) gives this rate for the finite-residue approximations of the actual cluster sets, extrema and coherent-cylinder modulus for raw and normalized, max and sum BL. The normalized factor uses the finite chosen normalization constant (not a numerical evaluation); no optimal-exponent assertion. Ten new exact modules independently strict replayed; [scope and verification](review-r32-support-tail/README.md).

**Genuine joint weak probability law and exact joint support.** [QuarticJointWeak.lean](QuarticJointWeak.lean) proves actual weak convergence of the empirical probability law of the four-dimensional vector of quartic coefficients. [QuarticJointClusterSet.lean](QuarticJointClusterSet.lean) identifies the actual joint subsequential limits with the compact image of a *single* coherent residue vector. [QuarticJointSupport.lean](QuarticJointSupport.lean) proves that the support of the genuine joint weak limit equals that very cluster set, using positive joint-neighborhood recurrence and joint shadowing. No Cartesian-product or independence assertion, and no formal Haar measure identification in these endpoints.

[QuarticNormalizedExplicitSharpCutoff.lean](QuarticNormalizedExplicitSharpCutoff.lean) provides a choice-independent analytic cutoff coefficient and explicit mass-gap thresholds for both normalized BL budgets with the improved inverse-third logarithmic rate. The coefficient is expressed through finite analytic constants, not numerically evaluated. [NormalizedQuarticWeightMassExact.lean](NormalizedQuarticWeightMassExact.lean) evaluates the actual first two reciprocal Fourier weight masses as W₁=2/π, W₂=2/π−1/2. This is supporting arithmetic for the remaining normalized oscillation proof, not the final normalized BL gap. Ten exact source files independently strict replayed; [verification](review-r32-joint-law/README.md).

### Further analytic bounds for the normalized residue separation

[NormalizedQuarticScalarMoments.lean](NormalizedQuarticScalarMoments.lean) proves genuine scalar-profile absolute cubic and fourth-moment upper bounds 21/10 and 13/2. [NormalizedQuarticMixtureUpper.lean](NormalizedQuarticMixtureUpper.lean) transfers them to the actual resonant mixtures; [NormalizedQuarticM1Lower.lean](NormalizedQuarticM1Lower.lean) establishes the actual first resonant fourth moment >3/8. [NormalizedQuarticActualB.lean](NormalizedQuarticActualB.lean) gives the full actual cubic coefficient upper and summability; [NormalizedQuarticKRLPGAP.lean](NormalizedQuarticKRLPGAP.lean) proves a finite normalized maximum-budget LP comparison with the stated proxy assumptions. These strengthen the verified gap ingredients but do not yet establish the final infinite normalized oscillation, which needs the actual finite-to-full mass-correction comparison.

[QuarticExplicitEmpiricalCutoff.lean](QuarticExplicitEmpiricalCutoff.lean) supplies the choice-independent analytic sharp cutoff for scalar and four-coordinate real Lipschitz empirical means, with explicit threshold restrictions for the normalized case. This is a cutoff-approximation error, not a sample-size convergence rate. Nine new exact sources independently strictly verified; [review](review-r32-gap-moments/README.md).

**Canonical uniform coherent probability and actual joint pushforward.** [CoherentEmpiricalFull.lean](CoherentEmpiricalFull.lean) constructs the unique probability on the coherent residue grid with exact uniform finite cylinders and proves full weak convergence of the natural-integer empirical grid laws. [CoherentTranslationInvariant.lean](CoherentTranslationInvariant.lean) verifies invariance under every modular grid translation, the defining uniform/Haar property (without claiming a Mathlib AddCommGroup/Haar typeclass instance). [QuarticJointMarginals.lean](QuarticJointMarginals.lean) identifies the actual four-dimensional empirical law as its continuous pushforward, with exact joint support and correct scalar marginals. [QuarticJointFiniteLawRate.lean](QuarticJointFiniteLawRate.lean) bounds the actual limiting probability integral's finite LP test discrepancy by K times the sum of the corresponding cutoff errors. No independence or product claim.

[NormalizedQuarticFullScalarGap.lean](NormalizedQuarticFullScalarGap.lean) now proves that the full actual scalar comparison margin is positive, using actual resonant coefficient lower bounds, explicit denominator tail sums, and actual normalization cap. The previously checked finite KR comparison still requires an end-to-end actual finite-to-infinite LP phase/limit connection; no global normalized BL nonconvergence claim from this scalar margin alone. Eleven new exact source modules independently strict replayed; [verification](review-r32-canonical-law-gap/README.md).


### Actual phase and finite normalized correction

[NormalizedQuarticFullPhase.lean](NormalizedQuarticFullPhase.lean) verifies the complete per-denominator full-series phase sign and magnitude relations (q=2, q=3, q=4–6, all q). [NormalizedQuarticFiniteProxyBridge.lean](NormalizedQuarticFiniteProxyBridge.lean) proves that the genuine finite grid normalized quartic mass correction equals the probability-centered phase proxy exactly. These are independently strictly replayed phase/normalization identities, **not yet** the normalized full-series nonconvergence theorem. The uniform finite-prefix coefficient estimates and comparison remain separate. [Verification](review-r33-phase/README.md).


**Unconditional normalized quartic maximum-budget nonconvergence.** [NormalizedQuarticActualClosedGap.lean](NormalizedQuarticActualClosedGap.lean) proves that the genuine full-series discrepancy `n * periodicMeasureBL false (finitePowerProbability n 4) (atomPowerProbability 4)` has different finite limits along `n=2k!` and `n=2k!+2`, with the first exceeding the second by strictly more than 1/4,000,000. In particular the normalized sharp order `Θ(1/n)` does not have a single leading constant. The proof uses actual finite-prefix cubic estimates, denominator counts, probability mass bounds, an exact rational finite LP comparison, and the genuine uniform cutoff limit. No extra comparison assumptions, no numerical quadrature, and no claim for the normalized sum-budget norm or general p. Twelve new exact sources independently strict replayed in addition to the previously published bridge; [verification](review-r33-normalized-max-gap/README.md).

[NormalizedQuarticActualGapCorollaries.lean](NormalizedQuarticActualGapCorollaries.lean) further establishes a gap greater than 1/4,000,000 in the actual limsup minus liminf and two separated values of the support of the genuine weak empirical probability limit. The complete fourteen-module independent delta replay has 293 exact recursive source files and 55 printed standard-axiom checkpoints. [Verification](review-r33-normalized-max-gap/README.md).


**Normalized sum-budget comparison and genuine weighted moment convergence.** [NormalizedQuarticSumProxyFinal.lean](NormalizedQuarticSumProxyFinal.lean) proves a uniform finite sum-budget phase comparison over the full budget simplex, including the explicit small-budget boost. [NormalizedQuarticSumFinalTransfer.lean](NormalizedQuarticSumFinalTransfer.lean) transfers an eventual positive finite LP gap to genuine all-frequency normalized sum-budget factorial limit, cluster and empirical-support separation statements. [NormalizedQuarticFullWeightedConvergence.lean](NormalizedQuarticFullWeightedConvergence.lean) proves the genuine weighted-fourth-moment convergence and exact resonance scaling. [NormalizedQuarticSumRationalCaps.lean](NormalizedQuarticSumRationalCaps.lean) verifies the rational comparison under specified first-moment and cubic coefficient hypotheses. The **actual strong numerical estimates are still under formalization**; this is not an unconditional Lean nonconvergence result for the normalized sum budget. Ten new exact sources independently strict verified; [verification](review-r34-normalized-sum-proxy/README.md).


**Weighted integral certificate ingredients.** [NormalizedQuarticWeightedMeshData.lean](NormalizedQuarticWeightedMeshData.lean) uses Lean kernel reduction to verify the 17×256 integer mesh sum and its rational cap; it does not by itself prove the analytic profile is enclosed by that table. [NormalizedQuarticWeightedNearTail.lean](NormalizedQuarticWeightedNearTail.lean) verifies analytic near-zero and far weighted quartic integral bounds conditional on explicit pointwise envelopes. [NormalizedQuarticSumWeakRationalCaps.lean](NormalizedQuarticSumWeakRationalCaps.lean) verifies a weaker sufficient scalar comparison with an explicit positive gap under its stated actual numerical assumptions. No claim of a complete normalized sum-budget proof in Lean. Three more exact sources independently strict verified; [verification](review-r34-weighted-certificate/README.md).

[NormalizedQuarticWeightedMeshBridge.lean](NormalizedQuarticWeightedMeshBridge.lean) connects the exact integer row table to a real middle-interval integral cap, conditional on the actual per-cell analytic enclosures. [NormalizedQuarticWeightedMomentCombine.lean](NormalizedQuarticWeightedMomentCombine.lean) combines real near/middle/far caps and yields a sufficient upper bound <0.0012 after the stated scaling and off-origin allowance. These are rigorous conditional bounds, not the still-pending analytic profile certificate. Two independently strict replayed exact modules; [verification](review-r35-weighted-combine/README.md).


**Actual normalized sum-budget finite-grid comparison and analytic point certificates.** [NormalizedQuarticActualSumGap.lean](NormalizedQuarticActualSumGap.lean) closes the genuine canonical finite Fourier-prefix LP comparison and phase/probability normalization under stated first-moment and cubic coefficient inequalities. It includes conditional strong, weak and ultra-weak positive scalar-gap versions. [NormalizedQuarticScalarPoint.lean](NormalizedQuarticScalarPoint.lean) gives genuine scalar profile enclosures via exact logarithm and integrated cosine correction, with Euler gamma bounded; [QuarticProfileSharperFar.lean](QuarticProfileSharperFar.lean) proves the sharper actual tail bound by two integrations by parts. [NormalizedQuarticFixedPolynomial.lean](NormalizedQuarticFixedPolynomial.lean) verifies exact fixed-point dyadic logarithm evaluations. The remaining analytic-to-table and cubic coefficient estimates are not yet fully formalized, so no unconditional Lean proof of normalized sum-budget oscillation is claimed. Fifteen new source modules independently strict replayed; [verification](review-r35-actual-sum-and-scalar/README.md).

[NormalizedQuarticWeightedJensen.lean](NormalizedQuarticWeightedJensen.lean) proves genuine weighted Jensen and scale bounds for the Fourier prefix resonance moments. [NormalizedQuarticWeightedScalar.lean](NormalizedQuarticWeightedScalar.lean) verifies the actual separate near/middle/far scalar integrals; [NormalizedQuarticFirstOffRational.lean](NormalizedQuarticFirstOffRational.lean) gives the off-origin rational denominator sum cap under the scalar moment hypothesis. The scalar total and actual off-origin connector remain to be assembled; no unconditional normalized sum-budget result. Three further independently strictly replayed sources; [verification](review-r35-weighted-scalar/README.md).


**Certified actual full cubic coefficients and origin point enclosures (R36).** [UniformCubeBLower.lean](UniformCubeBLower.lean) establishes unconditional bounds for the genuine infinite-series coefficients \(B_2\ge 560/10^6\), \(B_3\ge 308/10^7\). The proof uses [RadixConvolution.lean](RadixConvolution.lean), an exact kernel-checked integer polynomial packing argument, [UniformCubeAnchors.lean](UniformCubeAnchors.lean) and actual Fourier cubic integral estimates. These are full-series bounds, not yet the eventual finite-prefix bounds required for the normalized sum-budget endpoint. [NormalizedQuarticOriginProfile.lean](NormalizedQuarticOriginProfile.lean) proves genuine signed finite-prefix and tail enclosure for the actual origin profile; [NormalizedQuarticFixedScalarPoint.lean](NormalizedQuarticFixedScalarPoint.lean) proves exact rational point enclosures using the fixed-point correction recurrence, actual dyadic logarithm and gamma and the sharper far bound. The actual full mesh inequalities and total integral estimate remain open in Lean. No unconditional normalized sum-budget oscillation proof is claimed. All listed sources independently strict replayed; [verification](review-r36-actual-B-fixed-scalar/README.md).


**Uniform finite cubic lower bounds (R37).** [UniformFiniteUltraPrefix.lean](UniformFiniteUltraPrefix.lean) applies the actual grid comparison to every normalized finite Fourier prefix with at least sixteen positive modes, for q=2 or 3. [UniformFiniteUltraJ2.lean](UniformFiniteUltraJ2.lean) proves the actual cubic integrals at m=1,3,5,7 are at least 462/1000 for all M≥32, and [UniformFiniteUltraJ3.lean](UniformFiniteUltraJ3.lean) proves the actual cubic integrals at m=1,2,4,5 are at least 435/1000 for all M≥48. These are uniform finite-prefix estimates (no limit assumption), but the aggregate finite \(B_2,B_3\) transfer remains to be assembled. [Independent verification](review-r37-finite-cubic/README.md).


**Reduced integer mesh (R37).** [NormalizedQuarticWeighted64MeshData.lean](NormalizedQuarticWeighted64MeshData.lean) verifies the exact weighted fourth-power row sums of a 16×64 table (1024 cells instead of 4352) and a rational cap <2.19. These are proposed analytic cell bounds, not certified pointwise enclosures or a real-integral bound by themselves. The reduced grid is intended to be combined with a sharper far-tail proof; both the actual cell comparison and the final first-moment bound remain under formalization. [Independent verification](review-r37-reduced-mesh/README.md).


**Unconditional actual finite aggregate cubic bounds (R37).** [UniformFiniteUltraB2.lean](UniformFiniteUltraB2.lean) proves \(B_2(M)\ge562/10^6\) for every M≥32, and [UniformFiniteUltraB3.lean](UniformFiniteUltraB3.lean) proves \(B_3(M)\ge309/10^7\) for every M≥48; [UniformFiniteUltraBoth.lean](UniformFiniteUltraBoth.lean) gives both eventual Ultra scalar hypotheses for the actual truncated coefficients, with no extra assumptions. This closes the two finite cubic lower bounds required by the conditional normalized sum-budget comparison. The actual raw first-moment upper bound remains to be proved, so the complete unconditional normalized sum-budget oscillation is not claimed. [Independent verification](review-r37-finite-B/README.md).


**Coarse-point / fine-cell integer certificate (R38).** [NormalizedQuarticCoarseFineMeshData.lean](NormalizedQuarticCoarseFineMeshData.lean) stores 16×17 proposed coarse-point caps and independently checks the deterministic arithmetic for 2048 fine-cell envelopes: the exact weighted sum of those proposed bounds gives 2.153132313924693… <2.19. This reduces the required actual point comparisons from 1024 to 272, by using both endpoints of a coarse cell. It does not itself establish that the proposed bounds hold for the real profile. [NormalizedQuarticFixedDyadicCombine.lean](NormalizedQuarticFixedDyadicCombine.lean) gives the exact arithmetic dyadic input identities for the actual scalar interval program; [NormalizedQuarticOriginScalarLipschitz.lean](NormalizedQuarticOriginScalarLipschitz.lean) gives the actual positive scalar-profile relative Lipschitz inequality, not yet the full weighted origin-profile inequality. Only the actual scalar inequality and integer table arithmetic are asserted here. The actual point comparisons and final first-moment cap are still pending in Lean. [Independent verification](review-r38-coarse-fine/README.md).


**Actual normalized sum-budget oscillation: single remaining hypothesis (R38).** [UniformUltraBTransferDirect.lean](UniformUltraBTransferDirect.lean) directly combines the two unconditional finite cubic bounds with the actual finite LP comparison and final limit transfer. Under the sole remaining hypothesis that the canonical actual raw first moment is eventually at most 0.0012, it proves the genuine probability-normalized quartic sum-budget distinct factorial limits, nonconvergence, positive limsup/liminf and empirical-support gap, with explicit separation >1/(3×10^9). No additional assumptions on B₂ or B₃ remain. The raw first-moment inequality itself is not yet fully proved in Lean; this is a conditional theorem, not an unconditional resolution of the oscillation statement. [Independent verification](review-r38-direct-ultra/README.md).


**Actual origin interpolation and local weighted integrability (R38).** [NormalizedQuarticOriginLipschitzWeighted.lean](NormalizedQuarticOriginLipschitzWeighted.lean) proves the genuine infinite weighted origin-profile relative difference bound |H(b)−H(a)|≤2(b−a)/a for 0<a≤b, and actual absolute-value cell extension. [NormalizedQuarticOriginLocalIntegral.lean](NormalizedQuarticOriginLocalIntegral.lean) proves continuity on every positive closed interval and actual weighted fourth-power interval integrability (both absolute and ordinary fourth power). The genuine analytic interpolation and local interval-integrability prerequisites are independently verified. The actual numerical point comparisons and the global first-moment upper bound remain separate. [Independent verification](review-r38-origin-lipschitz/README.md).


**Actual non-origin weighted first-moment bound (R39).** [NormalizedQuarticWeightedScalarScaleExact.lean](NormalizedQuarticWeightedScalarScaleExact.lean) proves the genuine scalar weighted fourth moment is at most 1/5. [NormalizedQuarticAllFirstDenomLimits.lean](NormalizedQuarticAllFirstDenomLimits.lean) and [NormalizedQuarticActualFirstGridBridge.lean](NormalizedQuarticActualFirstGridBridge.lean) give the actual all-denominator convergence and exact finite grid decomposition. [NormalizedQuarticFirstOffCombined.lean](NormalizedQuarticFirstOffCombined.lean) proves the actual finite non-origin contribution is in [0,1/50000] for every nonempty prefix and the full actual denominator off-origin series is summable with total ≤1/50000. Hence the eventual actual total moment cap ≤0.0012 requires only actualFirst(1)<59/50000. The remaining origin inequality is not yet unconditionally proved in Lean. [Independent verification](review-r39-actual-off/README.md).


**Genuine origin moment: analytic reduction to the middle integral (R39).** [NormalizedQuarticOriginNearViaGeneric.lean](NormalizedQuarticOriginNearViaGeneric.lean) proves the actual H near bound \(|H(z)|≤2(-\log z+1)\) below 1/4096; [NormalizedQuarticOriginTailViaGeneric.lean](NormalizedQuarticOriginTailViaGeneric.lean) proves the actual far envelope \(|H(z)|≤15/(8z)\) for \(z≥16\). [NormalizedQuarticOriginMomentIntegrable.lean](NormalizedQuarticOriginMomentIntegrable.lean) proves actual positive-half weighted fourth-power integrability; [NormalizedQuarticOriginMomentScaleActual.lean](NormalizedQuarticOriginMomentScaleActual.lean) proves the exact scaling factor 1/(2π⁶). [NormalizedQuarticOriginActualMiddleCap.lean](NormalizedQuarticOriginActualMiddleCap.lean) proves the actual first moment at denominator one is <59/50000, and sufficiently long actual finite denominator-one first moments satisfy this strict bound, conditional only on the genuine middle integral from 1/4096 to 16 being <2.19. This closes the analytic reduction; the actual middle-integral numerical inequality is still pending and the normalized sum-budget result remains conditional. [Independent verification](review-r39-origin-analytic/README.md).


**Exact actual numerical evaluator and coarse/fine transfer (R40).** [NormalizedQuarticHornerKernelPointBridge.lean](NormalizedQuarticHornerKernelPointBridge.lean) connects a pure homogeneous integer Horner interval checker to the genuine real origin profile at each mesh node. [NormalizedQuarticCoarseFineReal.lean](NormalizedQuarticCoarseFineReal.lean) proves the actual weighted middle integral is <2.19 from exactly the 272 real point inequalities. [NormalizedQuarticCoarseFineFinalRealTransfer.lean](NormalizedQuarticCoarseFineFinalRealTransfer.lean) then establishes the eventual raw first-moment cap and actual normalized quartic sum-budget nonconvergence, limsup–liminf and empirical-support gap >1/(3·10⁹), conditional solely on those point inequalities. These sixteen modules have been independently source-replayed, with only standard Lean axioms. The unconditional aggregate has not yet completed independent replay and is not included in this release. [Evaluator review](review-r40-horner-bridge/README.md) · [Actual transfer review](review-r40-coarse-fine-real/README.md).


**Unconditional actual normalized quartic sum-budget oscillation (R40).** [NormalizedQuarticActualSumUnconditional.lean](NormalizedQuarticActualSumUnconditional.lean) proves all 272 real profile point bounds with exact kernel arithmetic, the genuine middle integral <2.19 and origin first moment <59/50000, and the eventual raw first moment ≤0.0012, without any numerical premise. If \(D_n\) denotes the periodic BL sum-budget distance between the normalized fourth-power centered-error probability and its rational atomic limit, then \(nD_n\) has two subsequence limits along \(n=2k!\) and \(n=2k!+2\) separated by >1/(3·10⁹). In particular it has no limit, its limsup–liminf gap is strictly positive with the same explicit lower bound, and the genuine empirical limit probability has two separated support points. This is specifically \(p=4\) and the sum budget, not a claim about all powers or all questions in the originating problem. [Independent verification](review-r40-unconditional/README.md).


**Additional phase comparison and joint-limit arithmetic (R44).** [NormalizedQuarticPhaseSeven.lean](NormalizedQuarticPhaseSeven.lean) verifies the exact phase-seven multipliers at denominators 2–8 and their universal bound. [NormalizedQuarticPhaseThreeMargin.lean](NormalizedQuarticPhaseThreeMargin.lean) provides an exact rational positive gap >1/100000 under the stated coefficient hypotheses. [NormalizedQuarticExcessProxyGap.lean](NormalizedQuarticExcessProxyGap.lean) proves a general finite normalized max-budget linear-program comparison under an arbitrary nonnegative excess-weight majorant, extending the earlier special tail estimate. [WeightedTotientTannery.lean](WeightedTotientTannery.lean) verifies the generic weighted sum-limit transfer. These are conditional and analytic ingredients for the distinct factorial-shift-three comparison, not yet an unconditional actual full-series shift-three theorem. [QuarticCoherentFactorial.lean](QuarticCoherentFactorial.lean) independently establishes genuine coherent-grid convergence for each fixed natural factorial shift and the reflected shift −1. It is a topology/arithmetic ingredient, not a claim of a new actual joint-support theorem. Five exact modules independently strict source-replayed; 18 printed standard-axiom checkpoints (14 phase/Tannery/proxy, four coherent). See the separate verification logs.


**General even-power max-budget comparison ingredients (R44).** [LargePowerWeightScaling.lean](LargePowerWeightScaling.lean) proves actual full Fourier denominator weight scaling. [LargePowerAggregateTail.lean](LargePowerAggregateTail.lean) gives the rigorously verified denominator-weighted totient tail estimates in its stated exponent range. [LargePowerNormalizedMaxLP.lean](LargePowerNormalizedMaxLP.lean) and [LargePowerEightLP.lean](LargePowerEightLP.lean) prove explicit finite normalized max-budget LP gaps at larger integer powers under the displayed analytic bounds and centering/phase hypotheses (the sharper comparison covers p≥8); they are not unconditional oscillation theorems of the actual normalized general-power laws. Actual higher-power coefficient/mass convergence and analytic transfer remain separate. [PhaseThreeFiniteWeighted.lean](PhaseThreeFiniteWeighted.lean), [PhaseThreeFiniteExcess.lean](PhaseThreeFiniteExcess.lean), and [PhaseSevenPeriod.lean](PhaseSevenPeriod.lean) establish generic finite nonnegative-weight phase-excess inequalities, signed q=2,3 contributions and exact period identity, not the actual full-series shift-three separation. Eleven new exact modules independently strict source-replayed (17 standard-axiom checkpoints) across the conditional large-power and phase algebra stages. The separate actual unconditional p=4 results remain unchanged.


**Generic joint-support geometry (R44).** [MetricShadowTransfer.lean](MetricShadowTransfer.lean) gives the exact metric-limit transfer for a shadowing sequence. [ThreePointGeometry.lean](ThreePointGeometry.lean) verifies a strictly positive two-coordinate determinant and the resulting noncollinearity under explicit coordinate separation and equality assumptions. Two independent strict source-replayed modules, three standard-axiom checkpoints. These are generic tools for the joint quartic profile; the actual joint three-support-point endpoint has not yet completed Lean verification.


**Sixth-power conditional normalized max-budget gap (R44).** [LargePowerSixScalarMargin.lean](LargePowerSixScalarMargin.lean) and [LargePowerSixLP.lean](LargePowerSixLP.lean) verify the exact positive scalar and finite LP comparison for p=6 with explicit gap (P·W₃⁵/50000)/M under the stated genuine analytical coefficient, mass, tail, phase and normalization hypotheses. Two more exact independently strict source-replayed modules, two standard-axiom endpoints. Actual sixth-power Fourier coefficient and limit transfer remain to be formalized; these conditional certificates are not an unconditional actual p=6 theorem.


### Actual quartic phase-three components (R45/R46)
Independent strict Lean replay verifies the exact limit of the canonical raw first moment as the totient-weighted denominator series, the truncated third-phase correction and its absolute excess bound, its exact actual finite Fourier-prefix/grid bridge, and the total canonical grid excess bound for N ≥ 9. These are actual Fourier/profile statements, not just scalar LP inputs. The final separation of normalized phase-three limit points is not established by this snapshot. Four modules, eleven standard-axiom checkpoints; exact source manifest and replay log under `review-r46-phase3-actual/`.


### Higher even powers: exact scalar profile and denominator-weight bounds (R46)
Four independently strict modules establish factorial scalar profile integral bounds, including the sharper bounds (3/10)n! for n ≥ 7 and (51/200)n! for n=5 or 6, the actual scalar logarithmic envelope, and the full normalized denominator weight bound (13/20)/k² for q≥2 and k>0. These are rigorous components of the higher-power analytic transfer; they do not establish actual higher-power oscillation or the full normalized BL limit. Six standard-axiom checkpoints; exact replay under `review-r46-large-power-scalar/`.


R46 follow-up: exact actual full normalized resonant mixture log and far envelopes, |H_q(y)| ≤ max(−log|y|−2,1) and ≤1/|y| for q>0 and y≠0, are now independently strict Lean, together with generic signed cosine integrability/core bounds and exact scalar signed-tail constants (three modules, ten standard checkpoints). The actual signed coefficient and full higher-power nonconvergence are not established by these ingredients.


### R47 independent finite-grid transfer and signed-integral lower bound
Two additional exact modules passed independent strict replay (four standard-axiom checkpoints). The phase-three theorem transfers explicit finite-grid phase/probability/total-mass and proxy bounds to the actual normalized quartic LP comparison; the displayed hypotheses are not silently discharged. The generic higher-power signed-integral theorem combines its logarithmic core with exact middle and far-tail lower bounds under the stated envelope/integrability assumptions. The canonical all-frequency phase separation and actual higher-power positive signed coefficient are not established by these two modules alone.


R47 adds an actual full normalized Fourier-weight logarithmic sum bound ≤ 663/1000 for every q≥2 (`fullResWeight_log_bound_six`), independently strict Lean with standard axioms. This is a p=6 analytic ingredient, not the full actual p=6 signed coefficient or nonconvergence theorem.


### R48: sharper fifth-denominator phase-three margin
The exact trigonometric bound |phaseSeven(rπ/5)|≤13/8 for every natural r and the resulting strengthened scalar phase-three margin (>3×10⁻⁶ under the revised sharp fifth-denominator/tail hypothesis and the weaker J=1/3 lower bounds) independently passed strict Lean (two source modules, four standard-axiom checkpoints). This is a narrower potential route to actual normalized quartic phase separation without the heavy ultra-prefix certificate. The remaining actual canonical grid/limit hypotheses have not yet been discharged in Lean; the scalar margin is not the final sequence nonconvergence theorem.

### R48: flexible exponent aggregate denominator tail
One exact independently strict Lean module proves summability and the totient-weighted aggregate denominator tail with any exponent 1<r≤2n under the displayed nonnegative pointwise majorant. This is a conditional analytic estimate with actual full denominator weights, not a complete higher-power oscillation theorem.

### R48: further high-denominator phase margin
The exact bound |P7(rπ/q)|≤q−7 for q≥7 and the sharpened conditional scalar phase-three comparison (>7.5×10⁻⁶ under the new finer excess-weight hypotheses) independently passed strict Lean. Two modules, five standard-axiom checkpoints. This does not establish the actual refined canonical grid cap or final full-series phase separation.
