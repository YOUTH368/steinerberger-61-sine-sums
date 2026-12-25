<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Steinerberger §61: harmonic sine sums

Lean proofs of cusp profiles, global limits, rational atoms and quantitative bounds for harmonic sine sums.

## Lean sources and replay

- [steinerberger-61-cusp: statement, toolchain, exact replay](steinerberger-61-cusp/README.md) · [Lean source example](steinerberger-61-cusp/ActualAtomTan.leanpart)

- [Actual general-p weak-circle law (Lean final theorem)](steinerberger-61-squared-error/ActualGeneralPWeak.lean) and [full proofs/replay instructions](steinerberger-61-squared-error/README.md). For every real p>1, the centered-error p-power density multiplied by n has a pure rational-atom weak limit, with positive masses depending on reduced denominators.
- [Sharp total rational-atom denominator tail](steinerberger-61-squared-error/ActualPRationalTailCount.lean): for every p>1, the actual target mass with denominator > Q is asymptotic to 6κ_p Q^(1−2p)/[π²(2p−1)].
- [Explicit error bound for the same actual denominator tail](steinerberger-61-squared-error/ActualPRationalTailErrorCombined.lean) and [quantitative rational-window ingredients](steinerberger-61-squared-error/GeneralLpLocalIntegralRate.lean) for bounded Lipschitz tests.
- [Explicit actual p=2 third-order expansion](steinerberger-61-squared-error/ActualThirdQuantitative.lean), with unscaled remainder O(log n/n⁴), and [quantified circle-test convergence](steinerberger-61-squared-error/ActualSquareC2.lean).

- **[Actual finite-n general-p Lipschitz weak rate](steinerberger-61-squared-error/GeneralLpLipschitzRate.lean)**: every real p>1 and n>=32, explicit K_p(G+L)n^(-(p-1)/(5p+4)) for the actual centered-error measure tested against bounded real Lipschitz periodic functions. [Eventual strict decrease](steinerberger-61-squared-error/AtomMassMonotone.lean) of the actual rational denominator masses, with explicit sufficient hypotheses.

- [Small mass threshold exact integer denominator cutoff](steinerberger-61-squared-error/AtomThresholdExactCutoff.lean), for every real p>1 (no numerical cutoff claimed).

- [Actual p=2 global strict atom mass monotonicity](steinerberger-61-squared-error/P2AtomMassGlobalMonotone.lean), both ordinary and q^5-scaled masses, and [Fourier energy / box Parseval](steinerberger-61-squared-error/P2LipschitzEnergyBoxParseval.lean).

- **[Actual p=2 Lipschitz discrepancy rate O(n^(-2/3))](steinerberger-61-squared-error/P2SharpLipschitzRate.lean)**, all integer n≥1, explicit bound on complex continuous Lipschitz circle tests, against the actual rational grid weak limit; exponent optimality is not asserted.

- [Actual rational atom mass-threshold distribution (all p>1)](steinerberger-61-squared-error/ActualPAtomDistributionFinal.lean): sharp number of atoms above κ_p/X^(2p+1), and sharp complementary small-atom mass as X→∞.

- [Explicit actual mass-threshold count error](steinerberger-61-squared-error/ActualAtomThresholdCountRate.lean): for every p>1, eventual normalized count error at most [2+log(2X)+15/π²]/X, with [actual exact denominator cutoff](steinerberger-61-squared-error/ActualAtomThresholdLocation.lean) satisfying |K−X|≤2.

- [Explicit complementary small-atom mass error (all p>1)](steinerberger-61-squared-error/ActualAtomThresholdMassRate.lean): eventual normalized O_p(log X/X) estimate with explicit constants, including atoms exactly at the threshold.

These are centered-error results associated with the sine-sum problem; they do not claim to resolve every original question about local maxima.

## Provenance

The cusp package was initially copied unchanged from the [public staging snapshot](https://github.com/YOUTH368/wowii-solved-problems/tree/cfbf8c711a9305e35411b3d8b1d6a0a4fb79cb66). Follow each package’s pinned toolchain, dependencies and replay instructions. The original statements, prior-work credits, and exact scope are documented in the package READMEs. AI assistance was used. Proof prose is CC BY 4.0 and Lean is MIT as indicated in the original packages.

[Adaptive full weak-error estimate](steinerberger-61-squared-error/GeneralPAdaptiveActualRate.lean): actual centered-sine density, p>1, p≠2, bounded periodic Lipschitz tests have error O_p((||ψ||∞+Lip ψ)n^{−(p−1)/p}). The separate p=2 theorem has a stronger n^(−2/3) rate.

[Critical power-summability of the normalized limiting rational atom law](steinerberger-61-squared-error/ActualNormalizedRenyi.lean): for p>1, the power series of the positive normalized atom weights converges exactly for real powers s>2/(2p+1), and the Shannon entropy is finite.

[Actual p=2 local diagonal and off-diagonal limits](steinerberger-61-squared-error/README.md):
additional exact scalar and fixed-grid diagonal asymptotics, common-cell
oscillatory cancellation, and a positive actual finite zero-group
integrated window. The full sharp global lower bound and exact
optimal bounded-Lipschitz constant remain separate.

[Actual local simple-root product bound and subquadratic lower-window scaling](steinerberger-61-squared-error/README.md):
the actual finite zero-group tent-ring contribution has explicit
positive rate n^(1−p), uniform over positive prefix lengths;
the coprime pair estimate covers sets under the stated a.e.
nearest-cell coverage hypotheses. These are rigorous supporting
results for the full sharp weak discrepancy, not its conclusion.

[Unconditional selected noncommon-root subquadratic pair estimate](steinerberger-61-squared-error/ActualSubquadraticSelectedPair.lean):
all positive integer frequencies, n≥2 and 0<r<1; the actual
integral bound has no additional nearest-cell coverage hypothesis.
Full nonlinear mixture and rational atom discrepancy require
further summation and comparison.

[Actual finite signed subquadratic Fourier-group mixing](steinerberger-61-squared-error/ActualSubquadraticFiniteMixing.lean):
uniform order n^(1−p) for every finite positive mode set and
arbitrary real weights, 1<p<2, with explicit coefficients and
no conditional pair premise. The infinite mixture and atom
profile comparison remain separate.

[Actual all fixed-pair off-diagonal discrepancy](steinerberger-61-squared-error/SharpAllOffdiagRate.lean):
for each distinct positive frequency pair, the n-scaled actual
tested product approaches the correct gcd-grid target at
O(1/n), uniformly over fixed sup-norm/Lipschitz test bounds.
Pair-dependent constants and cutoffs are explicit in scope.

[Uniform actual full weighted off-diagonal vanishing](steinerberger-61-squared-error/SharpOffdiagUniform.lean):
the n/log n scaled discrepancy of the n-normalized weighted
off-diagonal sum tends to zero uniformly over the stated
periodic Lipschitz test family. The diagonal/full sharp
bounded-Lipschitz limit remains separate.

[Actual diagonal sum and uniform finite Fourier-group mixing](steinerberger-61-squared-error/README.md):
full diagonal pair sum control, exact a.e. rational group
selection and local expression, and finite group error
O(n^(1−p)) uniformly in actual coefficient truncations for
1<p<2.

[Actual bounded-Lipschitz upper limiting coefficient](steinerberger-61-squared-error/SharpBLUpper.lean):
exact centered-sine discrepancy and rational atomic limit,
upper coefficient (6−8 log 2)/π⁴ through the independently
verified series identity. The matching full lower norm limit
is not claimed by this release.

**[Complete actual sharp bounded-Lipschitz norm limit at p=2](steinerberger-61-squared-error/SharpBLLimitClosed.lean)**:
the actual centered squared-error measure μ_n=n|G_n−G|² dx
and its exact rational atomic limit μ satisfy
lim (n/log n) ||μ_n−μ||_BL = (6−8 log 2)/π⁴
for the real periodic sum-budget BL norm. Both upper and lower
bounds and the closed constant are now fully Lean-verified
without additional mathematical hypotheses, independently
strictly replayed. Full source and ordered replay are linked in
the [package README](steinerberger-61-squared-error/README.md).
The p≠2 sharp rates and total variation are not asserted by
this endpoint.

[Actual rational profile integration and transfer](steinerberger-61-squared-error/README.md):
new actual local and circle-to-line identities, with conditional
pointwise and integrated profile bounds for general p and exact
scalar envelope rates. The complete p≠2 sharp BL theorem still
requires the full aggregation and comparison.

The [alternative maximum-budget BL norm](steinerberger-61-squared-error/SharpBLMaxNorm.lean)
has the same exact p=2 limiting coefficient as the sum-budget norm.

[Direct rational-prefix estimates and probability normalization](steinerberger-61-squared-error/README.md):
actual p=2 mass convergence and a quantitative normalization comparison;
new exact finite Fourier grouping, rational profile bounds, and
weighted subquadratic mixing. The complete sharp p≠2 rate remains open here.

**[Actual normalized probability-law sharp BL rate](steinerberger-61-squared-error/SharpProbabilityMeasureLimit.lean)**:
the two normalized actual probability laws have exact limiting BL
coefficient (6−8 log 2)/(π⁴ C₂) after scaling by n/log n.
Both probability laws and the measure-integral identity are Lean verified.

**[General real signed weight sharp BL functional theorem](steinerberger-61-squared-error/SharpSignedBLLimit.lean)**:
for absolute and absolute-log summable real Fourier weights,
the tested actual squared cosine-tail discrepancy against the
exact rational-grid functional has coefficient
Σ b_i²/(i+1)/(4π²) at log n/n. Full independent Lean verification;
arbitrary signed positive atomic target measure representation is separate.

**[Arbitrary signed weight genuine rational atomic limit](steinerberger-61-squared-error/SharpSignedGroupedMeasure.lean)**:
the preceding signed-weight functional theorem is now an actual
BL measure-distance theorem between two nonnegative finite measures.
The target combines all contributions at each rational grid point,
and a strictly positive kernel/sum-of-squares identity ensures
nonnegativity even for mixed-sign coefficients. Exact bounded-test
identity, atom masses and support are verified. Independent strict
Lean replay complete with standard axioms only.

[Actual subquadratic sharp upper-rate interfaces](steinerberger-61-squared-error/SharpActualSubquadraticRateDensityBound.lean):
uniform n^(1-p) finite-prefix and full-frequency upper bounds with
explicit remaining midpoint/density/target inputs, all new modules
independently strictly verified. The combined unconditional wrapper
has not passed independent replay; no matching lower bound claimed.

[Strict positivity of atoms and total mass](steinerberger-61-squared-error/SharpSignedGroupedStrict.lean):
the genuine signed-weight target has strictly positive mass for any
nonzero absolutely summable sequence; each rational atom's strict
positivity is characterized by resonance with a nonzero weight.

[Actual signed-weight sharp rate under either BL convention](steinerberger-61-squared-error/SharpSignedMeasureMaxNorm.lean):
the genuine measure theorem holds with the same exact coefficient
also under max(sup norm, Lipschitz seminorm)≤1.
[Mass normalization ingredients](steinerberger-61-squared-error/SharpSignedMassRate.lean):
actual total mass converges at O(1/n) without log moment.
New finite-prefix subquadratic lower ingredients are independently
verified; the full matching lower remains separate.

**[Exact genuine normalized probability BL asymptotic for signed weights](steinerberger-61-squared-error/SharpSignedProbabilityBLLimit.lean)**:
for every nonzero real signed absolute/log summable Fourier weight
sequence, both normalized laws are genuine probabilities (the finite
law eventually), and their BL distance times n/log n tends to
Σ b_i²/(i+1)/(4π² C₂). Full new exact independent replay with
standard axioms. Actual atom square formula also verified.

[Conditional actual full-frequency subquadratic lower rate](steinerberger-61-squared-error/SharpActualTentFixedScaleDensityBound.lean):
a fixed positive tent scale yields the signed test lower of
order n^(1−p), 1<p<2, with explicit midpoint, density-prefix
and rational atom convergence inputs. All new interface
modules independently verified; the closed unconditional
lower endpoint is still being pursued.

**[Closed actual subquadratic upper rate](steinerberger-61-squared-error/SharpActualSubquadraticRateClosed.lean)**:
for every real 1<p<2, the true all-frequency centered-sine p-error
measure and actual rational atomic law have bounded-Lipschitz
test discrepancy O_p(n^(1−p)). All prior scalar and cutoff inputs
are discharged. Full endpoint independently strict Lean verified;
matching unconditional lower remains separate.

[Exact compressed rational-atom square-sum formula](steinerberger-61-squared-error/SharpSignedAtomDenominator.lean):
for every reduced p/q, the genuine signed-weight target atom is
(1/(2q)) times the weighted sum of squared partial sums of the
q-multiple coefficient subsequence. Strict positivity iff some
nonzero weight resonates with q; identical masses for equal
reduced denominator. Absolute summability only, independent
strict Lean verification.

[Actual normalized rational atom formula](steinerberger-61-squared-error/SharpSignedNormalizedAtom.lean):
the explicit denominator-compressed square sum is divided by
the target total mass C₂ for the genuine probability law;
strict positivity iff a coefficient resonates with q.

[Normalized tent lower interface and superquadratic scalar ingredients](steinerberger-61-squared-error/README.md):
new normalized admissible BL tent and parametric finite-prefix
lower bound for p>1, plus exact local cell power-integral and
scaled Young control for p>2. Individually independently verified;
the full superquadratic rate is not claimed.

**[Matching closed actual subquadratic lower rate](steinerberger-61-squared-error/SharpActualSubquadraticLowerClosed.lean)**:
for every real 1<p<2, a fixed periodic tent test gives the actual
signed full-frequency discrepancy lower bound c_p n^(1−p)
for all sufficiently large n, with no analytic interface
assumptions. Dividing the tent by two fits the bounded-Lipschitz
sum-budget unit ball (the normalized tent bounds are separately
verified). Combined with the closed actual upper, the sharp
order is Theta(n^(1−p)). Strict author and independent exact
Lean replay passed with standard axioms only. This supersedes
the preceding lower-bound progress status; a direct formal
supremum wrapper remains separate.

[Actual superquadratic asymmetric pair-cover ingredients](steinerberger-61-squared-error/SharpSuperquadraticPairGlobal.lean):
the physically nearer internal cell admits explicit pointwise and
integrated asymmetric mixed-tail estimates; the actual noncommon
selected-root set is covered by the finite cell families. All
three new exact sources passed separate strict independent Lean
replays. The weighted global p>2 rate remains separate.

[Actual superquadratic noncommon mixed-pair bound](steinerberger-61-squared-error/SharpSuperquadraticPairBound.lean):
exact gcd folding and residue sums give an O(1/n) asymmetric
pair estimate with frequency growth l^(1-1/r) log l (r>1),
suitable for reciprocal-square weights. Independently strict
Lean verified; weighted global aggregation remains separate.


[Actual moving-ring density lower and rational-target test comparison](steinerberger-61-moving-ring-lower/README.md):
for every p>1 a scale-b/n periodic Lipschitz ring detects an actual centered-sine
power-error density lower bound of order 1/n. The same test has O(a²) atomic mass
under the stated rational denominator bound. Five exact sources author and
independently strictly replayed. The direct identification of the actual atomic
target and probability-normalized sharp p>2 result are separate.


[Actual superquadratic finite-frequency group mixing](steinerberger-61-squared-error/SharpActualSuperquadraticWeightedMixing.lean):
O(1/n) tested nonlinear mixing of actual centered-error prefixes, uniformly
in the frequency cutoff, for every p>2. Six new exact sources passed author
and independent strict replay. This does not yet assert the all-frequency
rational atomic discrepancy or the full sharp BL theorem.


**[Sharp all-frequency superquadratic tested discrepancy](steinerberger-61-squared-error/SharpActualSuperquadraticRateClosed.lean)**:
for every real p>2, the actual centered-sine power-error law versus its
actual rational atomic limiting law has upper O((G+L)/n), with no extra
analytic premise. The [actual admissible moving-test lower](steinerberger-61-squared-error/MovingRingActualLower.lean)
gives Ω(1/n), proving the sharp raw tested order Θ(1/n). Combined with
the earlier closed subquadratic and exact quadratic results, the three
regimes for all real p>1 are n^(1−p), log(n)/n, and 1/n, respectively.
This statement concerns bounded-Lipschitz tests; the new direct supremum
and normalized probability-law wrappers are separate. All new exact
sources passed strict author and independent replays using only standard
axioms. No claim of solving all local-extrema questions in §61.


**[Genuine raw and probability-normalized sharp BL norms, p>2](steinerberger-61-squared-error/MovingRingNormalizedSharpBL.lean)**:
actual withDensity finite measure and countable weighted Dirac atomic measure,
positive finite masses and genuine normalized probabilities. Direct
supremum sharp Θ(1/n) theorems for both sum and max BL test budgets, for raw
and normalized laws, are now strictly Lean verified independently. See
[raw actual measure BL](steinerberger-61-squared-error/MovingRingActualRawSharpBL.lean).
The earlier tested p>2 rate is upgraded to the actual measure norm; no
leading constant for the general multi-frequency case is claimed.


**Genuine raw and probability-normalized sharp BL norms, 1<p<2.**
The actual finite density and exact rational atomic measures, and their normalized probability laws, have sharp order Θ(n^(1−p)) under both periodic BL test budgets (sum and max). See [normalized theorem](steinerberger-61-squared-error/MovingRingNormalizedSubquadraticBL.lean) and [raw theorem](steinerberger-61-squared-error/MovingRingActualRawSubquadraticBL.lean). Five new exact sources passed independent strict replay. The normalization lower absorbs the mass error with a fixed suitably small ring scale. No exact general leading constant or absolute priority claim.


[Single-mode exact first-order mass correction, p>2](steinerberger-61-squared-error/OneModeActualCircleMass.lean): n(n∫₀¹|E_n|^p−C_p)→−C_p/2 for the actual one-mode cosine tail. The actual microscopic absolute first moment also converges, with strict independent Lean verification. Not yet the exact multi-frequency BL coefficient.


**[Exact one-mode raw max-BL constant, p>2](steinerberger-61-squared-error/OneModeActualMaxBLLimit.lean)**: for the actual single frequency cosine tail, nD_n→C_p/2+A_p, with actual mass and absolute first moment profile integrals. Strict independent Lean proof of exact direct test supremum and limit, no extra assumptions. This is not the precise constant for the original full multi-frequency problem.


**[All four single-mode exact BL asymptotic constants](steinerberger-61-squared-error/OneModeActualNormalizedSumBL.lean)**: for p>2, actual raw and probability-normalized periodic BL, sum and max budgets, exact limits nD_n are C_p/2+A_p (raw max), max(C_p/2,A_p) (raw sum), A_p/C_p (normalized both). Strict independent Lean verification; m=1 only.


**[Actual fixed positive frequency exact constants](steinerberger-61-squared-error/OneModeFrequencyMeasures.lean)**: for each fixed m≥1, real p>2, the actual finite and eventual probability measures with m-root target have exact periodic BL leading constants as above, with A_p replaced by A_p/m. [Critical actual p=2 first moment](steinerberger-61-squared-error/CriticalCircleLogMoment.lean) has exact coefficient 1/(4π²) in the n²/log n scaling. Actual finite rational phase and quartic pointwise/positive reciprocal-band ingredients verified, but full infinite-frequency exact constant and oscillation remain separate.


**[Actual critical p=2 single-mode BL constants](steinerberger-61-squared-error/CriticalSumBLLimit.lean)**: for m=1, (n/log n)D_n→1/(4π²) (raw, either sum or max) and 1/(2π²) (normalized, either budget). Exact finite mass and true critical logarithmic first moment, independently strictly Lean-verified. This is not the full multi-frequency leading constant.


[Finite-root LP limit interface and attainment](steinerberger-61-squared-error/FiniteModeLPAttainment.lean): exact periodic bounded Lipschitz trace extension, simultaneous cusps, finite LP attainment and conditional local-measure/tail/remainder-to-BL asymptotic transfer. Independent strict Lean verified, with analytic hypotheses explicit; original mixed-frequency analytic closure not yet proved.


**[Critical arbitrary fixed frequency exact BL](steinerberger-61-squared-error/CriticalFrequencyMeasures.lean)**: at p=2 every m≥1 has exact true periodic measure nD/log n limits 1/(4π²m) raw and 1/(2π²m) normalized, both norm budgets. Actual finite mixed Fourier local first mass and moment correction on rational progression and pure-profile Fourier inversion/positivity have also passed independent strict Lean verification. Full mixed-circle analytical assembly and all-frequency exact limit are still separate.


**[Actual full finite mixed-mode BL subsequential limits](steinerberger-61-squared-error/ActualFiniteModeAtomPositivity.lean)**: real p>2, arbitrary finite nonzero real coefficients, common denominator/rational residue progression, exact raw and normalized limits for both periodic BL budgets as attained finite LPs. Actual local masses and physical moments and global remainder are verified, no extra analytic premise. [Actual finite quartic raw max-BL nonconvergence](steinerberger-61-squared-error/ActualQuarticFiniteOscillation.lean) proved for nonnegative finite coefficients with positive modes 1 and 2, including explicit two-mode, independently strict Lean. The infinite-frequency exact coefficient oscillation is not yet claimed. Critical p=2 alternative actual cutoff and oscillatory tools supplement the pre-existing exact full critical result.


[True global finite-mode measures and probability BL LP limits](steinerberger-61-squared-error/ActualFiniteModeGlobalMeasures.lean): genuine finite withDensity and weighted Dirac objects, actual normalized probabilities, exact periodic BL supremum limits. Independent strict Lean verification of fixed finite frequency mixtures, every p>2.


[Quartic full-frequency cutoff ingredients](steinerberger-61-squared-error/QuarticTupleCommonGeometry.lean): actual noncommon tuple mixing bounds, uniform microscopic local tuple discrepancy and exact common-root partition. Independently strictly verified; final infinite weighted cutoff transfer remains in progress.


[Actual quartic selected cell transport and error](steinerberger-61-squared-error/QuarticTupleCommonError.lean): exact common-root microscopic transport and uniform local test error under scalar midpoint premise. Independent strict verification; global weighted sum and cutoff remain separate.


**[Original infinite quartic raw max-BL arithmetic oscillation](steinerberger-61-squared-error/QuarticOriginalProgressionGap.lean)**: unconditional actual p=4 original centered sine measure, n times its raw max-budget bounded-Lipschitz distance to the rational atom measure has no finite limit; a fixed pair of integer progressions stays separated by a positive gap. This supersedes the earlier finite-only scope. Sixteen new modules independently strict verified; [verification and precise scope](steinerberger-61-squared-error/review-r27/README.md).


[Two honest factorial limit values](steinerberger-61-squared-error/QuarticFactorialLimitTransfer.lean): full original p4 raw max scaled distance converges to distinct finite numbers along n=2k! and n=2k!−1. [Actual normalized probability uniform cutoff](steinerberger-61-squared-error/ActualQuarticNormalizedProbability.lean) proved separately, no normalized oscillation claim. Both exact new results independently strictly verified.


**[Raw sum-BL original full quartic oscillation](steinerberger-61-squared-error/QuarticOriginalSumOscillation.lean)** and [normalized probability common factorial limit](steinerberger-61-squared-error/ActualQuarticNormalizedFactorialComplete.lean): the raw sum and max distances have distinct two factorial sublimits, but normalization makes the same pair equal separately for either budget. **[Full raw max](steinerberger-61-squared-error/QuarticProfiniteLimitMap.lean) and [raw sum](steinerberger-61-squared-error/QuarticSumProfiniteClusterMap.lean) profinite cluster maps** characterize every finite subsequential limit as a compact continuous image; finite LP extrema approximate the exact cluster extrema. Exact independently strict Lean verified. See [verification and scope](steinerberger-61-squared-error/review-r29/README.md).


**R29 additional result:** [Exact raw liminf and limsup](steinerberger-61-squared-error/QuarticActualExtremaLimit.lean) for both bounded-Lipschitz conventions are attained by divergent subsequences of the original full quartic error measure. The same vanishing cutoff controls approximation of these extrema by finite residue LP extrema, and every sufficiently large index lies between the finite extrema with cutoff error plus arbitrary positive slack. Strict independent replays: [scope and receipt](steinerberger-61-squared-error/review-r29/raw-extrema.md).

[Quantitative approximation of the entire raw cluster set](steinerberger-61-squared-error/QuarticRawClusterApproximation.lean): for either budget the finite LP residue values and the genuine cluster set approximate each other within the vanishing cutoff, and the cluster width has an explicit strictly positive lower bound. No claim that the cluster set is an interval.

[Actual normalized probability cluster map](steinerberger-61-squared-error/QuarticNormalizedProfiniteClusterMap.lean): both BL budget conventions have a complete compact cluster set equal to the continuous image of coherent factorial residues, with uniformly vanishing finite-prefix approximation. This result does not assert that the image is nonconstant or constant; the earlier equality of two specific normalized factorial limits continues to hold. Strict independent source-first replay passed.


[Actual normalized cluster extrema](steinerberger-61-squared-error/QuarticNormalizedProfiniteExtrema.lean): both budget conventions have attained minimum and maximum cluster values, approximated by the finite LP extrema. [Fixed shift limit transfer](steinerberger-61-squared-error/ActualQuarticNormalizedShiftTransfer.lean) establishes finite normalized limits along every fixed nonnegative shift of twice the factorial, and transfers any certified eventual finite LP separation to distinct actual limits (the gap premise is conditional). [Finite complement symmetry](steinerberger-61-squared-error/ActualQuarticNormalizedGeneralSymmetry.lean) covers every finite-grid residue. Strict independent source-first verification. No claim of full normalized oscillation from these modules alone.


[Polynomial raw quartic cutoff](steinerberger-61-squared-error/QuarticCutoffPolynomialRate.lean) now bounds the explicit all-frequency approximation error by C/(M+1)^(1/4), with a summable product envelope. Eight separately checked analytic and exact integer-certificate support modules for the normalized max-BL separation problem are documented in [R30 verification](steinerberger-61-squared-error/review-r30/normalized-gap-support.md). Those conditional and local inequalities are not a full normalized nonconvergence theorem. Independent strict Lean replays passed.

### Quartic empirical averages, extrema and reflection

For the actual raw and normalized probability quartic scaled BL distances, both BL conventions, [QuarticEmpiricalActual.lean](steinerberger-61-squared-error/QuarticEmpiricalActual.lean) establishes convergence of the Cesàro average of every fixed real Lipschitz test to a finite limit, with error bounded by its Lipschitz constant times the corresponding cutoff tail when approximated by finite residue means. This is an empirical averaging theorem, not pointwise convergence or a formalized Haar probability-law pushforward. [QuarticNormalizedActualExtrema.lean](steinerberger-61-squared-error/QuarticNormalizedActualExtrema.lean) proves that genuine normalized liminf and limsup are attained and gives finite-residue approximation of these and the full cluster set. [ActualQuarticNormalizedComplementTransfer.lean](steinerberger-61-squared-error/ActualQuarticNormalizedComplementTransfer.lean) proves equal finite limits along 2k!+j and 2k!−1−j for every fixed natural j, for each normalized BL budget separately. [QuarticPolynomialClusterRate.lean](steinerberger-61-squared-error/QuarticPolynomialClusterRate.lean) gives O(M^(-1/4)) finite-grid and extrema approximation for the raw cluster sets. All six exact source files independently strictly replayed. [Scope and evidence](steinerberger-61-squared-error/review-r31-empirical/README.md).

**Profinite shadowing and positive empirical recurrence.** [QuarticActualProfiniteShadowing.lean](steinerberger-61-squared-error/QuarticActualProfiniteShadowing.lean) proves that each actual raw or normalized quartic scaled BL sequence differs by o(1) from its corresponding coherent-residue map evaluated at the integer index. Each neighborhood of every actual cluster value contains the entire sufficiently late part of some fixed nonempty residue class modulo Q_M. [QuarticActualRecurrenceDensity.lean](steinerberger-61-squared-error/QuarticActualRecurrenceDensity.lean) strengthens this to an eventual empirical visit fraction at least 1/(2Q_M)>0, for both raw and normalized budgets. This does not assert an exact overall visit density or normalized nonconvergence. Four new modules independently strict Lean replayed; [verification](steinerberger-61-squared-error/review-r31-recurrence/README.md).

### Joint quartic empirical statistics and full reciprocal-profile cubic bounds

[QuarticActualJointCesaro.lean](steinerberger-61-squared-error/QuarticActualJointCesaro.lean) proves simultaneous limiting Cesàro statistics for all four actual distance coefficients (raw and normalized, max and sum BL), tested by any globally Lipschitz function of the four coordinates in sum distance. All coordinates share the same residue j; the finite-grid mean error is at most K times the sum of the four cutoff tails. This is not a product-law assertion.

The [full Q3]( steinerberger-61-squared-error/NormalizedQuarticFullCubicQ3.lean) and [full Q2]( steinerberger-61-squared-error/NormalizedQuarticFullCubicQ2.lean) native reciprocal-profile results establish nonnegative full cubic cosine coefficients and explicit unconditional lower bounds J₂(1/2)≥1/10, J₃(1/3), J₃(2/3)≥1/3 for the precise normalized reciprocal weights in the files. Exact finite integer-box certificate integration, weight normalization and dominated passage to the full profile are independently strict verified. The remaining connection to the actual original resonant scaling, total variation/KR comparison and final normalized BL oscillation is not claimed by these modules. Eighteen new exact sources dual verified; [scope and replay](steinerberger-61-squared-error/review-r31-joint-cubic/README.md).

**Genuine empirical probability weak limits.** [ActualQuarticEmpiricalWeak.lean](steinerberger-61-squared-error/ActualQuarticEmpiricalWeak.lean) proves existence of a genuine real ProbabilityMeasure weak limit for each of the four actual empirical distributions (raw/normalized × max/sum BL): the equal-weight law of the first N actual coefficient values, with multiplicity. Bounded Lipschitz average convergence plus compact support give weak convergence, hence bounded continuous tests converge. The precise Haar pushforward identification and full joint probability law remain classical paper results, not these Lean endpoints.

**Actual resonant cubic coefficient scaling.** [NormalizedQuarticActualResonantLink.lean](steinerberger-61-squared-error/NormalizedQuarticActualResonantLink.lean) identifies the reciprocal weight mass exactly with the actual Fourier sum and scales the cubic cosine integral to the actual unnormalized resonant profile with factor W_q³/q. The actual lower bounds for q2 and q3 are W₂³/20 and W₃³/9 (m=1,2), respectively. No final normalized BL separation is asserted until the transport and mass comparison are assembled. Four new exact source targets dual strict replayed; [scope](steinerberger-61-squared-error/review-r31-weak-law/README.md).

**Exact support of the genuine empirical probability limit.** For each of the four scalar cases (raw/normalized × max/sum BL), [QuarticEmpiricalSupportEquality.lean](steinerberger-61-squared-error/QuarticEmpiricalSupportEquality.lean) proves that the support of the actual weak limiting empirical probability measure equals the full actual cluster set. Every cluster point receives positive mass in every neighborhood, and asymptotic shadowing prevents mass outside that compact cluster set. This is a genuine probability measure result; no Haar identification, joint vector support theorem, or additional normalized oscillation is claimed here.

**Sharper finite-residue approximation.** [QuarticSharpProductTail.lean](steinerberger-61-squared-error/QuarticSharpProductTail.lean) bounds the explicit frequency cutoff error by a constant times (M+1)^(-1/3)(13+4 log(M+1)), improving the earlier inverse-quarter polynomial estimate. [QuarticSharpClusterRate.lean](steinerberger-61-squared-error/QuarticSharpClusterRate.lean) gives this rate for the finite-residue approximations of the actual cluster sets, extrema and coherent-cylinder modulus for raw and normalized, max and sum BL. The normalized factor uses the finite chosen normalization constant (not a numerical evaluation); no optimal-exponent assertion. Ten new exact modules independently strict replayed; [scope and verification](steinerberger-61-squared-error/review-r32-support-tail/README.md).

**Genuine joint weak probability law and exact joint support.** [QuarticJointWeak.lean](steinerberger-61-squared-error/QuarticJointWeak.lean) proves actual weak convergence of the empirical probability law of the four-dimensional vector of quartic coefficients. [QuarticJointClusterSet.lean](steinerberger-61-squared-error/QuarticJointClusterSet.lean) identifies the actual joint subsequential limits with the compact image of a *single* coherent residue vector. [QuarticJointSupport.lean](steinerberger-61-squared-error/QuarticJointSupport.lean) proves that the support of the genuine joint weak limit equals that very cluster set, using positive joint-neighborhood recurrence and joint shadowing. No Cartesian-product or independence assertion, and no formal Haar measure identification in these endpoints.

[QuarticNormalizedExplicitSharpCutoff.lean](steinerberger-61-squared-error/QuarticNormalizedExplicitSharpCutoff.lean) provides a choice-independent analytic cutoff coefficient and explicit mass-gap thresholds for both normalized BL budgets with the improved inverse-third logarithmic rate. The coefficient is expressed through finite analytic constants, not numerically evaluated. [NormalizedQuarticWeightMassExact.lean](steinerberger-61-squared-error/NormalizedQuarticWeightMassExact.lean) evaluates the actual first two reciprocal Fourier weight masses as W₁=2/π, W₂=2/π−1/2. This is supporting arithmetic for the remaining normalized oscillation proof, not the final normalized BL gap. Ten exact source files independently strict replayed; [verification](steinerberger-61-squared-error/review-r32-joint-law/README.md).

### Further analytic bounds for the normalized residue separation

[NormalizedQuarticScalarMoments.lean](steinerberger-61-squared-error/NormalizedQuarticScalarMoments.lean) proves genuine scalar-profile absolute cubic and fourth-moment upper bounds 21/10 and 13/2. [NormalizedQuarticMixtureUpper.lean](steinerberger-61-squared-error/NormalizedQuarticMixtureUpper.lean) transfers them to the actual resonant mixtures; [NormalizedQuarticM1Lower.lean](steinerberger-61-squared-error/NormalizedQuarticM1Lower.lean) establishes the actual first resonant fourth moment >3/8. [NormalizedQuarticActualB.lean](steinerberger-61-squared-error/NormalizedQuarticActualB.lean) gives the full actual cubic coefficient upper and summability; [NormalizedQuarticKRLPGAP.lean](steinerberger-61-squared-error/NormalizedQuarticKRLPGAP.lean) proves a finite normalized maximum-budget LP comparison with the stated proxy assumptions. These strengthen the verified gap ingredients but do not yet establish the final infinite normalized oscillation, which needs the actual finite-to-full mass-correction comparison.

[QuarticExplicitEmpiricalCutoff.lean](steinerberger-61-squared-error/QuarticExplicitEmpiricalCutoff.lean) supplies the choice-independent analytic sharp cutoff for scalar and four-coordinate real Lipschitz empirical means, with explicit threshold restrictions for the normalized case. This is a cutoff-approximation error, not a sample-size convergence rate. Nine new exact sources independently strictly verified; [review](steinerberger-61-squared-error/review-r32-gap-moments/README.md).

**Canonical uniform coherent probability and actual joint pushforward.** [CoherentEmpiricalFull.lean](steinerberger-61-squared-error/CoherentEmpiricalFull.lean) constructs the unique probability on the coherent residue grid with exact uniform finite cylinders and proves full weak convergence of the natural-integer empirical grid laws. [CoherentTranslationInvariant.lean](steinerberger-61-squared-error/CoherentTranslationInvariant.lean) verifies invariance under every modular grid translation, the defining uniform/Haar property (without claiming a Mathlib AddCommGroup/Haar typeclass instance). [QuarticJointMarginals.lean](steinerberger-61-squared-error/QuarticJointMarginals.lean) identifies the actual four-dimensional empirical law as its continuous pushforward, with exact joint support and correct scalar marginals. [QuarticJointFiniteLawRate.lean](steinerberger-61-squared-error/QuarticJointFiniteLawRate.lean) bounds the actual limiting probability integral's finite LP test discrepancy by K times the sum of the corresponding cutoff errors. No independence or product claim.

[NormalizedQuarticFullScalarGap.lean](steinerberger-61-squared-error/NormalizedQuarticFullScalarGap.lean) now proves that the full actual scalar comparison margin is positive, using actual resonant coefficient lower bounds, explicit denominator tail sums, and actual normalization cap. The previously checked finite KR comparison still requires an end-to-end actual finite-to-infinite LP phase/limit connection; no global normalized BL nonconvergence claim from this scalar margin alone. Eleven new exact source modules independently strict replayed; [verification](steinerberger-61-squared-error/review-r32-canonical-law-gap/README.md).


### Actual phase and finite normalized correction

[NormalizedQuarticFullPhase.lean](steinerberger-61-squared-error/NormalizedQuarticFullPhase.lean) verifies the complete per-denominator full-series phase sign and magnitude relations (q=2, q=3, q=4–6, all q). [NormalizedQuarticFiniteProxyBridge.lean](steinerberger-61-squared-error/NormalizedQuarticFiniteProxyBridge.lean) proves that the genuine finite grid normalized quartic mass correction equals the probability-centered phase proxy exactly. These are independently strictly replayed phase/normalization identities, **not yet** the normalized full-series nonconvergence theorem. The uniform finite-prefix coefficient estimates and comparison remain separate. [Verification](steinerberger-61-squared-error/review-r33-phase/README.md).


**Unconditional normalized quartic maximum-budget nonconvergence.** [NormalizedQuarticActualClosedGap.lean](steinerberger-61-squared-error/NormalizedQuarticActualClosedGap.lean) proves that the genuine full-series discrepancy `n * periodicMeasureBL false (finitePowerProbability n 4) (atomPowerProbability 4)` has different finite limits along `n=2k!` and `n=2k!+2`, with the first exceeding the second by strictly more than 1/4,000,000. In particular the normalized sharp order `Θ(1/n)` does not have a single leading constant. The proof uses actual finite-prefix cubic estimates, denominator counts, probability mass bounds, an exact rational finite LP comparison, and the genuine uniform cutoff limit. No extra comparison assumptions, no numerical quadrature, and no claim for the normalized sum-budget norm or general p. Twelve new exact sources independently strict replayed in addition to the previously published bridge; [verification](steinerberger-61-squared-error/review-r33-normalized-max-gap/README.md).

[NormalizedQuarticActualGapCorollaries.lean](steinerberger-61-squared-error/NormalizedQuarticActualGapCorollaries.lean) further establishes a gap greater than 1/4,000,000 in the actual limsup minus liminf and two separated values of the support of the genuine weak empirical probability limit. The complete fourteen-module independent delta replay has 293 exact recursive source files and 55 printed standard-axiom checkpoints. [Verification](steinerberger-61-squared-error/review-r33-normalized-max-gap/README.md).


**Normalized sum-budget comparison and genuine weighted moment convergence.** [NormalizedQuarticSumProxyFinal.lean](steinerberger-61-squared-error/NormalizedQuarticSumProxyFinal.lean) proves a uniform finite sum-budget phase comparison over the full budget simplex, including the explicit small-budget boost. [NormalizedQuarticSumFinalTransfer.lean](steinerberger-61-squared-error/NormalizedQuarticSumFinalTransfer.lean) transfers an eventual positive finite LP gap to genuine all-frequency normalized sum-budget factorial limit, cluster and empirical-support separation statements. [NormalizedQuarticFullWeightedConvergence.lean](steinerberger-61-squared-error/NormalizedQuarticFullWeightedConvergence.lean) proves the genuine weighted-fourth-moment convergence and exact resonance scaling. [NormalizedQuarticSumRationalCaps.lean](steinerberger-61-squared-error/NormalizedQuarticSumRationalCaps.lean) verifies the rational comparison under specified first-moment and cubic coefficient hypotheses. The **actual strong numerical estimates are still under formalization**; this is not an unconditional Lean nonconvergence result for the normalized sum budget. Ten new exact sources independently strict verified; [verification](steinerberger-61-squared-error/review-r34-normalized-sum-proxy/README.md).


**Weighted integral certificate ingredients.** [NormalizedQuarticWeightedMeshData.lean](steinerberger-61-squared-error/NormalizedQuarticWeightedMeshData.lean) uses Lean kernel reduction to verify the 17×256 integer mesh sum and its rational cap; it does not by itself prove the analytic profile is enclosed by that table. [NormalizedQuarticWeightedNearTail.lean](steinerberger-61-squared-error/NormalizedQuarticWeightedNearTail.lean) verifies analytic near-zero and far weighted quartic integral bounds conditional on explicit pointwise envelopes. [NormalizedQuarticSumWeakRationalCaps.lean](steinerberger-61-squared-error/NormalizedQuarticSumWeakRationalCaps.lean) verifies a weaker sufficient scalar comparison with an explicit positive gap under its stated actual numerical assumptions. No claim of a complete normalized sum-budget proof in Lean. Three more exact sources independently strict verified; [verification](steinerberger-61-squared-error/review-r34-weighted-certificate/README.md).

[NormalizedQuarticWeightedMeshBridge.lean](steinerberger-61-squared-error/NormalizedQuarticWeightedMeshBridge.lean) connects the exact integer row table to a real middle-interval integral cap, conditional on the actual per-cell analytic enclosures. [NormalizedQuarticWeightedMomentCombine.lean](steinerberger-61-squared-error/NormalizedQuarticWeightedMomentCombine.lean) combines real near/middle/far caps and yields a sufficient upper bound <0.0012 after the stated scaling and off-origin allowance. These are rigorous conditional bounds, not the still-pending analytic profile certificate. Two independently strict replayed exact modules; [verification](steinerberger-61-squared-error/review-r35-weighted-combine/README.md).


**Actual normalized sum-budget finite-grid comparison and analytic point certificates.** [NormalizedQuarticActualSumGap.lean](steinerberger-61-squared-error/NormalizedQuarticActualSumGap.lean) closes the genuine canonical finite Fourier-prefix LP comparison and phase/probability normalization under stated first-moment and cubic coefficient inequalities. It includes conditional strong, weak and ultra-weak positive scalar-gap versions. [NormalizedQuarticScalarPoint.lean](steinerberger-61-squared-error/NormalizedQuarticScalarPoint.lean) gives genuine scalar profile enclosures via exact logarithm and integrated cosine correction, with Euler gamma bounded; [QuarticProfileSharperFar.lean](steinerberger-61-squared-error/QuarticProfileSharperFar.lean) proves the sharper actual tail bound by two integrations by parts. [NormalizedQuarticFixedPolynomial.lean](steinerberger-61-squared-error/NormalizedQuarticFixedPolynomial.lean) verifies exact fixed-point dyadic logarithm evaluations. The remaining analytic-to-table and cubic coefficient estimates are not yet fully formalized, so no unconditional Lean proof of normalized sum-budget oscillation is claimed. Fifteen new source modules independently strict replayed; [verification](steinerberger-61-squared-error/review-r35-actual-sum-and-scalar/README.md).

[NormalizedQuarticWeightedJensen.lean](steinerberger-61-squared-error/NormalizedQuarticWeightedJensen.lean) proves genuine weighted Jensen and scale bounds for the Fourier prefix resonance moments. [NormalizedQuarticWeightedScalar.lean](steinerberger-61-squared-error/NormalizedQuarticWeightedScalar.lean) verifies the actual separate near/middle/far scalar integrals; [NormalizedQuarticFirstOffRational.lean](steinerberger-61-squared-error/NormalizedQuarticFirstOffRational.lean) gives the off-origin rational denominator sum cap under the scalar moment hypothesis. The scalar total and actual off-origin connector remain to be assembled; no unconditional normalized sum-budget result. Three further independently strictly replayed sources; [verification](steinerberger-61-squared-error/review-r35-weighted-scalar/README.md).


**Certified actual full cubic coefficients and origin point enclosures (R36).** [UniformCubeBLower.lean](steinerberger-61-squared-error/UniformCubeBLower.lean) establishes unconditional bounds for the genuine infinite-series coefficients \(B_2\ge 560/10^6\), \(B_3\ge 308/10^7\). The proof uses [RadixConvolution.lean](steinerberger-61-squared-error/RadixConvolution.lean), an exact kernel-checked integer polynomial packing argument, [UniformCubeAnchors.lean](steinerberger-61-squared-error/UniformCubeAnchors.lean) and actual Fourier cubic integral estimates. These are full-series bounds, not yet the eventual finite-prefix bounds required for the normalized sum-budget endpoint. [NormalizedQuarticOriginProfile.lean](steinerberger-61-squared-error/NormalizedQuarticOriginProfile.lean) proves genuine signed finite-prefix and tail enclosure for the actual origin profile; [NormalizedQuarticFixedScalarPoint.lean](steinerberger-61-squared-error/NormalizedQuarticFixedScalarPoint.lean) proves exact rational point enclosures using the fixed-point correction recurrence, actual dyadic logarithm and gamma and the sharper far bound. The actual full mesh inequalities and total integral estimate remain open in Lean. No unconditional normalized sum-budget oscillation proof is claimed. All listed sources independently strict replayed; [verification](steinerberger-61-squared-error/review-r36-actual-B-fixed-scalar/README.md).


**Uniform finite cubic lower bounds (R37).** [UniformFiniteUltraPrefix.lean](steinerberger-61-squared-error/UniformFiniteUltraPrefix.lean) applies the actual grid comparison to every normalized finite Fourier prefix with at least sixteen positive modes, for q=2 or 3. [UniformFiniteUltraJ2.lean](steinerberger-61-squared-error/UniformFiniteUltraJ2.lean) proves the actual cubic integrals at m=1,3,5,7 are at least 462/1000 for all M≥32, and [UniformFiniteUltraJ3.lean](steinerberger-61-squared-error/UniformFiniteUltraJ3.lean) proves the actual cubic integrals at m=1,2,4,5 are at least 435/1000 for all M≥48. These are uniform finite-prefix estimates (no limit assumption), but the aggregate finite \(B_2,B_3\) transfer remains to be assembled. [Independent verification](steinerberger-61-squared-error/review-r37-finite-cubic/README.md).


**Reduced integer mesh (R37).** [NormalizedQuarticWeighted64MeshData.lean](steinerberger-61-squared-error/NormalizedQuarticWeighted64MeshData.lean) verifies the exact weighted fourth-power row sums of a 16×64 table (1024 cells instead of 4352) and a rational cap <2.19. These are proposed analytic cell bounds, not certified pointwise enclosures or a real-integral bound by themselves. The reduced grid is intended to be combined with a sharper far-tail proof; both the actual cell comparison and the final first-moment bound remain under formalization. [Independent verification](steinerberger-61-squared-error/review-r37-reduced-mesh/README.md).


**Unconditional actual finite aggregate cubic bounds (R37).** [UniformFiniteUltraB2.lean](steinerberger-61-squared-error/UniformFiniteUltraB2.lean) proves \(B_2(M)\ge562/10^6\) for every M≥32, and [UniformFiniteUltraB3.lean](steinerberger-61-squared-error/UniformFiniteUltraB3.lean) proves \(B_3(M)\ge309/10^7\) for every M≥48; [UniformFiniteUltraBoth.lean](steinerberger-61-squared-error/UniformFiniteUltraBoth.lean) gives both eventual Ultra scalar hypotheses for the actual truncated coefficients, with no extra assumptions. This closes the two finite cubic lower bounds required by the conditional normalized sum-budget comparison. The actual raw first-moment upper bound remains to be proved, so the complete unconditional normalized sum-budget oscillation is not claimed. [Independent verification](steinerberger-61-squared-error/review-r37-finite-B/README.md).


**Coarse-point / fine-cell integer certificate (R38).** [NormalizedQuarticCoarseFineMeshData.lean](steinerberger-61-squared-error/NormalizedQuarticCoarseFineMeshData.lean) stores 16×17 proposed coarse-point caps and independently checks the deterministic arithmetic for 2048 fine-cell envelopes: the exact weighted sum of those proposed bounds gives 2.153132313924693… <2.19. This reduces the required actual point comparisons from 1024 to 272, by using both endpoints of a coarse cell. It does not itself establish that the proposed bounds hold for the real profile. [NormalizedQuarticFixedDyadicCombine.lean](steinerberger-61-squared-error/NormalizedQuarticFixedDyadicCombine.lean) gives the exact arithmetic dyadic input identities for the actual scalar interval program; [NormalizedQuarticOriginScalarLipschitz.lean](steinerberger-61-squared-error/NormalizedQuarticOriginScalarLipschitz.lean) gives the actual positive scalar-profile relative Lipschitz inequality, not yet the full weighted origin-profile inequality. Only the actual scalar inequality and integer table arithmetic are asserted here. The actual point comparisons and final first-moment cap are still pending in Lean. [Independent verification](steinerberger-61-squared-error/review-r38-coarse-fine/README.md).


**Actual normalized sum-budget oscillation: single remaining hypothesis (R38).** [UniformUltraBTransferDirect.lean](steinerberger-61-squared-error/UniformUltraBTransferDirect.lean) directly combines the two unconditional finite cubic bounds with the actual finite LP comparison and final limit transfer. Under the sole remaining hypothesis that the canonical actual raw first moment is eventually at most 0.0012, it proves the genuine probability-normalized quartic sum-budget distinct factorial limits, nonconvergence, positive limsup/liminf and empirical-support gap, with explicit separation >1/(3×10^9). No additional assumptions on B₂ or B₃ remain. The raw first-moment inequality itself is not yet fully proved in Lean; this is a conditional theorem, not an unconditional resolution of the oscillation statement. [Independent verification](steinerberger-61-squared-error/review-r38-direct-ultra/README.md).


**Actual origin interpolation and local weighted integrability (R38).** [NormalizedQuarticOriginLipschitzWeighted.lean](steinerberger-61-squared-error/NormalizedQuarticOriginLipschitzWeighted.lean) proves the genuine infinite weighted origin-profile relative difference bound |H(b)−H(a)|≤2(b−a)/a for 0<a≤b, and actual absolute-value cell extension. [NormalizedQuarticOriginLocalIntegral.lean](steinerberger-61-squared-error/NormalizedQuarticOriginLocalIntegral.lean) proves continuity on every positive closed interval and actual weighted fourth-power interval integrability (both absolute and ordinary fourth power). The genuine analytic interpolation and local interval-integrability prerequisites are independently verified. The actual numerical point comparisons and the global first-moment upper bound remain separate. [Independent verification](steinerberger-61-squared-error/review-r38-origin-lipschitz/README.md).


**Actual non-origin weighted first-moment bound (R39).** [NormalizedQuarticWeightedScalarScaleExact.lean](steinerberger-61-squared-error/NormalizedQuarticWeightedScalarScaleExact.lean) proves the genuine scalar weighted fourth moment is at most 1/5. [NormalizedQuarticAllFirstDenomLimits.lean](steinerberger-61-squared-error/NormalizedQuarticAllFirstDenomLimits.lean) and [NormalizedQuarticActualFirstGridBridge.lean](steinerberger-61-squared-error/NormalizedQuarticActualFirstGridBridge.lean) give the actual all-denominator convergence and exact finite grid decomposition. [NormalizedQuarticFirstOffCombined.lean](steinerberger-61-squared-error/NormalizedQuarticFirstOffCombined.lean) proves the actual finite non-origin contribution is in [0,1/50000] for every nonempty prefix and the full actual denominator off-origin series is summable with total ≤1/50000. Hence the eventual actual total moment cap ≤0.0012 requires only actualFirst(1)<59/50000. The remaining origin inequality is not yet unconditionally proved in Lean. [Independent verification](steinerberger-61-squared-error/review-r39-actual-off/README.md).


**Genuine origin moment: analytic reduction to the middle integral (R39).** [NormalizedQuarticOriginNearViaGeneric.lean](steinerberger-61-squared-error/NormalizedQuarticOriginNearViaGeneric.lean) proves the actual H near bound \(|H(z)|≤2(-\log z+1)\) below 1/4096; [NormalizedQuarticOriginTailViaGeneric.lean](steinerberger-61-squared-error/NormalizedQuarticOriginTailViaGeneric.lean) proves the actual far envelope \(|H(z)|≤15/(8z)\) for \(z≥16\). [NormalizedQuarticOriginMomentIntegrable.lean](steinerberger-61-squared-error/NormalizedQuarticOriginMomentIntegrable.lean) proves actual positive-half weighted fourth-power integrability; [NormalizedQuarticOriginMomentScaleActual.lean](steinerberger-61-squared-error/NormalizedQuarticOriginMomentScaleActual.lean) proves the exact scaling factor 1/(2π⁶). [NormalizedQuarticOriginActualMiddleCap.lean](steinerberger-61-squared-error/NormalizedQuarticOriginActualMiddleCap.lean) proves the actual first moment at denominator one is <59/50000, and sufficiently long actual finite denominator-one first moments satisfy this strict bound, conditional only on the genuine middle integral from 1/4096 to 16 being <2.19. This closes the analytic reduction; the actual middle-integral numerical inequality is still pending and the normalized sum-budget result remains conditional. [Independent verification](steinerberger-61-squared-error/review-r39-origin-analytic/README.md).


**Exact actual numerical evaluator and coarse/fine transfer (R40).** [NormalizedQuarticHornerKernelPointBridge.lean](steinerberger-61-squared-error/NormalizedQuarticHornerKernelPointBridge.lean) connects a pure homogeneous integer Horner interval checker to the genuine real origin profile at each mesh node. [NormalizedQuarticCoarseFineReal.lean](steinerberger-61-squared-error/NormalizedQuarticCoarseFineReal.lean) proves the actual weighted middle integral is <2.19 from exactly the 272 real point inequalities. [NormalizedQuarticCoarseFineFinalRealTransfer.lean](steinerberger-61-squared-error/NormalizedQuarticCoarseFineFinalRealTransfer.lean) then establishes the eventual raw first-moment cap and actual normalized quartic sum-budget nonconvergence, limsup–liminf and empirical-support gap >1/(3·10⁹), conditional solely on those point inequalities. These sixteen modules have been independently source-replayed, with only standard Lean axioms. The unconditional aggregate has not yet completed independent replay and is not included in this release. [Evaluator review](steinerberger-61-squared-error/review-r40-horner-bridge/README.md) · [Actual transfer review](steinerberger-61-squared-error/review-r40-coarse-fine-real/README.md).


**Unconditional actual normalized quartic sum-budget oscillation (R40).** [NormalizedQuarticActualSumUnconditional.lean](steinerberger-61-squared-error/NormalizedQuarticActualSumUnconditional.lean) proves all 272 real profile point bounds with exact kernel arithmetic, the genuine middle integral <2.19 and origin first moment <59/50000, and the eventual raw first moment ≤0.0012, without any numerical premise. If \(D_n\) denotes the periodic BL sum-budget distance between the normalized fourth-power centered-error probability and its rational atomic limit, then \(nD_n\) has two subsequence limits along \(n=2k!\) and \(n=2k!+2\) separated by >1/(3·10⁹). In particular it has no limit, its limsup–liminf gap is strictly positive with the same explicit lower bound, and the genuine empirical limit probability has two separated support points. This is specifically \(p=4\) and the sum budget, not a claim about all powers or all questions in the originating problem. [Independent verification](steinerberger-61-squared-error/review-r40-unconditional/README.md).


**Additional phase comparison and joint-limit arithmetic (R44).** [NormalizedQuarticPhaseSeven.lean](steinerberger-61-squared-error/NormalizedQuarticPhaseSeven.lean) verifies the exact phase-seven multipliers at denominators 2–8 and their universal bound. [NormalizedQuarticPhaseThreeMargin.lean](steinerberger-61-squared-error/NormalizedQuarticPhaseThreeMargin.lean) provides an exact rational positive gap >1/100000 under the stated coefficient hypotheses. [NormalizedQuarticExcessProxyGap.lean](steinerberger-61-squared-error/NormalizedQuarticExcessProxyGap.lean) proves a general finite normalized max-budget linear-program comparison under an arbitrary nonnegative excess-weight majorant, extending the earlier special tail estimate. [WeightedTotientTannery.lean](steinerberger-61-squared-error/WeightedTotientTannery.lean) verifies the generic weighted sum-limit transfer. These are conditional and analytic ingredients for the distinct factorial-shift-three comparison, not yet an unconditional actual full-series shift-three theorem. [QuarticCoherentFactorial.lean](steinerberger-61-squared-error/QuarticCoherentFactorial.lean) independently establishes genuine coherent-grid convergence for each fixed natural factorial shift and the reflected shift −1. It is a topology/arithmetic ingredient, not a claim of a new actual joint-support theorem. Five exact modules independently strict source-replayed; 18 printed standard-axiom checkpoints (14 phase/Tannery/proxy, four coherent). See the separate verification logs.


**General even-power max-budget comparison ingredients (R44).** [LargePowerWeightScaling.lean](steinerberger-61-squared-error/LargePowerWeightScaling.lean) proves actual full Fourier denominator weight scaling. [LargePowerAggregateTail.lean](steinerberger-61-squared-error/LargePowerAggregateTail.lean) gives the rigorously verified denominator-weighted totient tail estimates in its stated exponent range. [LargePowerNormalizedMaxLP.lean](steinerberger-61-squared-error/LargePowerNormalizedMaxLP.lean) and [LargePowerEightLP.lean](steinerberger-61-squared-error/LargePowerEightLP.lean) prove explicit finite normalized max-budget LP gaps at larger integer powers under the displayed analytic bounds and centering/phase hypotheses (the sharper comparison covers p≥8); they are not unconditional oscillation theorems of the actual normalized general-power laws. Actual higher-power coefficient/mass convergence and analytic transfer remain separate. [PhaseThreeFiniteWeighted.lean](steinerberger-61-squared-error/PhaseThreeFiniteWeighted.lean), [PhaseThreeFiniteExcess.lean](steinerberger-61-squared-error/PhaseThreeFiniteExcess.lean), and [PhaseSevenPeriod.lean](steinerberger-61-squared-error/PhaseSevenPeriod.lean) establish generic finite nonnegative-weight phase-excess inequalities, signed q=2,3 contributions and exact period identity, not the actual full-series shift-three separation. Eleven new exact modules independently strict source-replayed (17 standard-axiom checkpoints) across the conditional large-power and phase algebra stages. The separate actual unconditional p=4 results remain unchanged.


**Generic joint-support geometry (R44).** [MetricShadowTransfer.lean](steinerberger-61-squared-error/MetricShadowTransfer.lean) gives the exact metric-limit transfer for a shadowing sequence. [ThreePointGeometry.lean](steinerberger-61-squared-error/ThreePointGeometry.lean) verifies a strictly positive two-coordinate determinant and the resulting noncollinearity under explicit coordinate separation and equality assumptions. Two independent strict source-replayed modules, three standard-axiom checkpoints. These are generic tools for the joint quartic profile; the actual joint three-support-point endpoint has not yet completed Lean verification.


**Sixth-power conditional normalized max-budget gap (R44).** [LargePowerSixScalarMargin.lean](steinerberger-61-squared-error/LargePowerSixScalarMargin.lean) and [LargePowerSixLP.lean](steinerberger-61-squared-error/LargePowerSixLP.lean) verify the exact positive scalar and finite LP comparison for p=6 with explicit gap (P·W₃⁵/50000)/M under the stated genuine analytical coefficient, mass, tail, phase and normalization hypotheses. Two more exact independently strict source-replayed modules, two standard-axiom endpoints. Actual sixth-power Fourier coefficient and limit transfer remain to be formalized; these conditional certificates are not an unconditional actual p=6 theorem.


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
