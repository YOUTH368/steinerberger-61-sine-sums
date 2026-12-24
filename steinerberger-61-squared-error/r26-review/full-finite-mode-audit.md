# Independent source-first audit — R25 one microscopic cosine mode

Author files copied byte-for-byte before replay; source manifest records immutable versions.
Replayed in isolated directory using Lean 4.33.1, Mathlib commit
0df444a360eaa60ab8c11dca51a86af692955474, warningAsError=true.
Only source-identical previously independent artifacts are reused:
SharpSuperMidpointNarrow, SuperquadraticGroupMixing, GeneralLpWindow,
GeneralLpEnvelope (exact comparison against author's prerequisite copies),
and independently replayed SingleModeActualProfileDerivative.
All fresh endpoints are built from neutral source copies; no new author
.olean reused. Per-module .exit and .neutral.log files govern actual status.

Mathematical scope:
* Midpoint cell estimate is for all real A, k>=1, with centered cell
  [-1/2,1/2] and error |A|/(4k²)+1/(2k³). Finite telescoping and
  conditional midpoint tail transfer are subsequently instantiated at the
  *actual* signed discrete tail and improper integral.
* The actual profile P(y) is the negative of the improper cosine-tail
  integral, with log-singular behavior at 0; n(error(n,y/n)-P(y))→
  +cos(2πy)/2 for y≠0. Sign agrees with the omitted initial half-cell.
  This is not a claim at y=0.
* |·|^p first derivative applies even at P=0 for actual p>1.
  The integrable power-difference envelope requires p>2; DCT works on
  expanding micro-window [-n/2,n/2], omits the single singular point
  only a.e., and explicitly controls the profile mass outside window.
* Combination yields first correction to micro mass
  M_n=∫_{|y|≤n/2}|error(n,y/n)|^p, M=∫ℝ|P(y)|^p:
  n(M_n−M)→∫ p|P|^(p−2)P cos(2πy)/2. No extra analytic assumption.
* Actual first absolute moment of the microscopic profile and convergence
  of truncated |y| weighted microscopic moment are separately verified
  in root's SingleModeActualFirstMoment (for p>2).
* Integration by parts exploits derivative of y|P(y)|^p/2,
  equal to |P|^p/2 + p|P|^(p−2)P cos(2πy)/2. Boundary contributions
  vanish at ±∞ and zero; two one-sided fundamental theorem arguments give
  exact correction coefficient −M/2 when p>2. This reduces the mass
  correction to a closed scalar multiple, not yet the BL norm correction.
* These are one-mode actual analytic ingredients. They neither by
  themselves establish the actual periodic-circle rescaling equality,
  nor the bounded-Lipschitz norm exact coefficient, nor multimode constants.
  No originality or priority claim made.
* Appended actual circle identity: M_n=n∫₀¹|error(n,x)|^p dx,
  by change of variables and actual period-one property. Consequently
  n(n∫₀¹|error(n,x)|^p dx−M)→−M/2 for all real p>2, no extra analytical
  premise. This endpoint was independently replayed, not inferred from
  micro mass alone.
  
All 11 copied files now have strict exit 0 and their printed endpoint
axiom sets contain only propext, Classical.choice, Quot.sound.
The exact new source SHAs and actual prior dependency matches are attached.
No GitHub write performed.
* R25 appended exact circle first-moment bridge: for all p>2,
  n²∫_{−1/2}^{1/2}|x| |E_n(x)|^p dx→∫ℝ|y| |P(y)|^p.
  This is distance from zero on the centered unit period, not an
  uncentered coordinate moment. The source has fresh strict exit0,
  as does the actual scaling identity used therein. No BL norm assembly
  is inferred without the remaining exact upper/lower test argument.
* Actual one-mode max-budget BL finite identity, independently strict:
  for n≥2, p>2, under halfMass n p≤M, equals M−halfMass + halfMoment.
  The actual admissible periodic function ψ(x)=circleGap(x)−1 has global
  supremum |ψ|≤1 and Lipschitz constant ≤1, and realizes the upper bound
  exactly. Both nonempty/BddAbove of the test supremum are constructed.
  The condition on mass is explicit here; a further eventual-sign
  assembly is needed for an unconditional asymptotic theorem.
* FINAL unconditional actual one-mode max-budget BL asymptotic passes.
  p>2, norm budget max(sup norm, Lipschitz constant)≤1, period one:
  n D_n→M/2+∫ℝ |y| |P(y)|^p dy. Mass M>0 is proved via actual
  derivative at y=1 and local open support, so the signed correction
  forces eventual mass deficit. Limits combined with finite norm
  identity; neither external analytic assumption nor a mere upper bound.
  Applies to one actual raw cosine mode, unnormalized; no assertion for
  sum-budget BL, normalized case, or actual multi-frequency sine series.
  All 14 new modules have strict exit 0 and printed endpoints standard.
* R25 normalized max-budget exact endpoint appended: nonzero actual half
  mass implies normalized probability test, finite sSup equals halfMoment /
  halfMass via the same gap−1 extremizer. Positivity of limiting mass and
  convergence force eventual positive denominator, and actual moment
  asymptotics give n D_n→A_p/M_p without any extra hypothesis for p>2,
  A_p=∫ℝ |y| |P(y)|^p. Unlike the raw case the mass deficit cancels.
  This is one-mode probability-vs-δ0, not multi-frequency normalized atom
  measure. Fresh strict exit0 and standard printed endpoint only.
* R25 fixed clipping extension (p>2, ε>0 independently, not uniform
  shrinking ε), exact centered-circle convergence
  n²∫ min(|x|,ε)|E_n(x)|^p dx→A_p by micro rescaling and DCT;
  integrable envelope established via unclipped weighted profile.
  This gives the clipped witness lower bound after dividing by 1+ε.
  Fresh strict exit0 standard three.
* R25 raw one-mode sum-budget norm (G,L≥0, G+L≤1) exact first-order
  asymptotic nD_n→max(M_p/2,A_p) for p>2. Actual weighted bound is a
  convex combination of mass deficit and transport; constant test 1
  realizes the former and min(circleGap,ε)/(1+ε) the latter's limiting
  A_p/(1+ε) for every fixed ε>0. No unjustified exchange of ε and n;
  existing independently verified abstract assembly applies. A_p>0
  proved by local open support away from zero. Actual sSup nonempty /
  bounded above. Fresh strict exit0 with only standard three.
* FINAL normalized sum-budget exact asymptotic nD_n→A_p/M_p for p>2.
  Mass term cancels exactly because finite measure is normalized against
  δ0. Upper follows Lipschitz ≤1; fixed clipped tests give
  A_p/(M_p(1+ε)), denominator eventually positive by mass convergence,
  and abstract clipped-test assembly takes the supremum. Same limiting
  coefficient as normalized max-budget, without a finite-n equality
  claim for sum-budget. Actual probability from one cosine mode only.
  Fresh 18th module strict exit0 printed standard three axioms.
* R25 general fixed single positive integer frequency m now independently
  strict. Averaging over all m preimages preserves sup norm and divides
  Lipschitz bound by m, ties actual period-one integral and uniform
  m-grid atom evaluation to base function. Converse sharp test is obtained
  by composition with m*x (scaled circle-gap transport). Hence four
  exact fixed-m limits for all real p>2: raw max M/2+A/m, raw sum
  max(M/2,A/m), normalized max and sum A/(mM). Clipped witness argument
  supplies sum-case limit, not a finite-n identity. No uniform m→∞,
  no arbitrary coefficient or multiple-mode assertion. All three fresh
  exact copied modules strict exit0; six printed standard endpoints.
* R25 actual Lean Measure ℝ wrapper independently strict (SHA5d89a713…).
  Nonnegative finite density n|E_n(mx)|^p on (0,1] and finite atomic
  measure with m atoms, each M_p/m at j/m for j=0,…,m−1. All grid
  masses positive for fixed m>0 and p>2; no duplicated endpoints.
  Atom at 0 is correctly identified with endpoint 1 by allowed
  period-one test functions; thus this is periodic BL on circle
  represented by real measures, NOT unrestricted real-line BL.
  Total univ masses are ENNReal.ofReal of actual halfMass and M_p,
  proving finite mass (even where no explicit IsFiniteMeasure
  instance is declared). Probability wrappers have actual
  IsProbabilityMeasure, atom unconditionally and finite-n law
  eventually under positive-mass limit. Their four asymptotics are
  genuine integral test supremum identities, not assumed measures.
  Fresh 22nd module strict exit0; all 5 printed standard endpoints.
* R25 finite-mode conditional LP six modules independently exact strict.
  All 57 recursive closure source SHA values matched against neutral
  copies / exact independently replayed prior prerequisites. 28 new
  source manifest includes all one-mode and finite LP pieces, prior
  public/cold prerequisites were reused rather than rebuilt now.
  FiniteModeCircleExtension proves iff admissible trace iff pairwise
  circle-Lipschitz root data & bounds, with clipped min-of-cones
  constructive extension and exact local positive cusp under strict gaps.
  FiniteModeCuspOptimization uses κ∈(0,1), scaled v and budget slack
  (1−κ)/2 for both G,L; all roots in [0,1) so distinct roots have
  positive circle separation. Local cusp slope is strictL and objective
  converges exactly; does not require an impossible cusp at G=0.
  FiniteModeBLLimitAssembly requires odd scaled test functionals,
  uniform upper with e_n→0, and convergence for every admissible
  exact cusp test. Under these explicit inputs proves sup actual tests
  tends to finite LP optimum under either budget; no actual Fourier
  analysis implied. LP nonempty and BddAbove from bounded budgets.
  FiniteModeCellMeasureTransfer supplies two analytic inputs using
  arbitrary positive measures on real local coordinate with integrable
  distance, per-root mass correction convergence, first moment
  convergence, and vanishing exterior first moment for every δ>0.
  No assumption of probability or actual density, no wrap-around
  partition constructed here. FiniteModeCellPerturbation includes
  exact local finite-measure mass/transport decomposition and
  uniform remainder-to-zero transfer to actual BL sup; still assumes
  explicit approximation, local mass & moment & exterior limits.
  FiniteModeLPAttainment: continuous finite-coordinate objective on
  compact closed feasible product box; nonroot values can be replaced
  by 0, so max attained with all original feasible values represented.
  All 10 printed endpoints standard three, six .exit=0. This is
  constructive geometric/conditional analytic support for future
  mixed-mode proof; actual finite-mode Fourier analytic hypotheses
  remain unproved in this package. No external write.
* R26 prior-freeze generic finite scalar Power/Mass/MomentTransfer
  exact 3 fresh strict pass; all 25 dependency source SHAs matched.
  Power pointwise transfer valid p>1 under N(k)→∞ and
  N(k)(S_k(y)−H(y))→B(y). General mass DCT p>2 with measurable inputs,
  profile envelope for powers p−1,p, uniform O(1/N) approximation
  over |y|≤Nδ, fixed 0<δ≤1/2, and scalar pointwise correction.
  Truncated correction minus vanishing exterior profile tail yields
  exact first correction of local mass. Weighted first moment and
  optional exterior cutoff (fixed ε>0) via integrable envelope;
  limit ∫|y||H|^p or 0 respectively. All are GENERAL analytic
  transfers conditional on scalar approximation and envelopes;
  no actual mixed Fourier or nonresonant kernel expansion claim.
  Four printed endpoints standard three. Prior exact dependencies
  reused; all new source files exact fresh compile.
* R26 actual weighted finite-mode local transfer c2af0298…: fresh strict
  3 endpoints, no hypothetical scalar uniform approximation left for
  separated rational cells h/Q, positive finite frequencies m, signed
  weights b. Actual base signed cos-tail profile, nonres modes zero
  profile, all p>1 uniform profile powers. Rational nonzero residues
  have circle gap≥1/Q, shift ≤1/(2Q), yielding uniform nonres
  O(Q/n); resonant uniform midpoint estimate gives O(1/n). Summing
  absolute coefficients yields explicit K and bound for all nonzero y
  in |y|≤nδ, δ satisfying mδ≤1/(2Q) for every m. Prior exact
  ActualFiniteRationalPhase independent artifact provides scalar
  pointwise correction; checked every overlapping source of the
  independent rational-phase and local proof directories byte-identical.
  Still needs actual mass/moment DCT assembly and global rational-cell
  cover/exterior remainder for full finite mixed-mode exact norm limit.
  Public GeneralLpUniformEnvelope prerequisite was also independently
  compiled strictly at exact source SHA9ff32fab…fa72, but not ultimately
  imported by this source. It is a pre-existing public module, not
  counted as new theorem.
* R26 completed actual finite local mass and moment DCT at each rational
  h/Q, along n=Qk+j, arbitrary (finite) signed coefficient array,
  positive integer frequencies, Q>0 and real p>2. Explicit safe radius
  δ=1/[2Q(1+Σ m)] satisfies δ≤1/2 and mδ≤1/(2Q).
  Actual local scalar/profile/first-correction and envelopes are used,
  hence no generic analytic premises remain in these local limits.
  Mass first correction ∫p |H|^(p−2) H B, raw first moment ∫|y||H|^p,
  and exterior cutoff limit0 for every fixed positive macroscopic ε
  all hold at this explicit radius. SHA bd373558…c3dbb strict fresh
  exit0 with two printed standard endpoints. The missing global
  circle decomposition, tail error and exact norm assembly are not
  claimed by these local endpoints, regardless of earlier generic LP.
* R26 physical local cell transform SHA473f503a…29dcc6 strict.
  Real physical centered interval [h/Q−δ,h/Q+δ] is not a
  circle partition yet. Exact scaling maps microscopic mass to
  n∫physical |finiteModeTail|^p and microscopic first moment
  to n²∫physical |x−h/Q||finiteModeTail|^p (including optional
  exterior cutoff). Along n=Qk+j, actual physical local mass
  corrected limit and actual first-moment/exterior limit hold
  under δ small as earlier. No additional integrability or
  scalar hypothesis supplied. Fresh strict exit0 standard
  two printed endpoints; no global norm conclusion here.
* R26 globally complete raw actual finite-mixed LP module group
  CellMeasure/GridGeometry/GridRemainder/GlobalBL exact fresh strict.
  CellMeasure: nonnegative genuine measure supported in actual centered
  closed interval, density n |Σ b_m E_n(mx)|^p for n≥2 else zero;
  finite mass and distance integrable, physical mass correction /
  transport first moment / exterior cutoff with second n factor.
  GridGeometry: full finite Q-grid r=h/Q (0≤h<Q), all centers
  distinct in [0,1), δ=gridRadius explicitly positive and 2δ<1/Q.
  Grid cells disjoint in one shifted period [−δ,1−δ]. If each
  positive frequency divides Q, integer phase nearest any complement
  point must lie at some grid center (or excluded outside period);
  hence circle gap≥δ on complement for all supported frequencies.
  GridRemainder: |actual tail|≤Σ|b|/(δ n); uniform n² weighted
  integral remainder ≤(Σ|b|/δ)^p n^(2−p)→0 for p>2. True
  period integral decomposes exactly into disjoint cells plus remainder,
  endpoints measure zero and test period-one. No infinite-support
  tail or uniform Q assumption. GlobalBL applies generic cell LP
  transfer with all its analytic premises now explicitly discharged.
  Actual raw scaled discrepancy T_k(ψ)=n(n∫₀¹ψ|Σ b E_n(mx)|^p
  −Σ_r M_r ψ(r)), n=Qk+j. Both norm budgets, arbitrary finite signed
  coefficient arrays (including zero), m positive, m|Q, Q>0, p>2,
  any natural j fixed. Exact limit equals LPOptimal with actual
  signed mass correction and transport moment sum. Extra grid
  centers with zero resonant profile contribute zero to objective;
  admissible Lipschitz extension covers all centers. This is
  unconditional actual finite mixed-mode RAW result, not merely
  earlier conditional theorem. Four new module exit0; nine printed
  endpoints standard three. Genuine global measure wrapper and
  normalized laws may follow separately; no infinite-mode assertion.
* R26 normalized finite actual mixed-mode final endpoint
  SHA74239e3f…4819d, independently strict exit0. Total correction
  converges by constant test and uniform exterior estimate, source
  total mass→atom total mass C, assumed C>0 (necessary probability
  domain, not yet shown for all nonzero signed arrays in this module).
  Thus eventual positive denominator; normalized local mass correction
  c#_r=(c_r−M_r Σc/C)/C, transport I_r/C, exterior moment limit0,
  actual normalized test discrepancy equals scaled raw discrepancy
  with constant/atom subtraction and source division. Uniform
  remainder→0 after source division and finite LP transfer yields
  exact normalized both-budget limits. Actual finite sums, common
  Q progression, fixed p>2, all other assumptions raw theorem. Not an
  infinite coefficient result or a global Measure wrapper. Fresh
  strict log one standard endpoint.
* R26 nontriviality final SHA10892d50…4910c fresh strict.
  Let M be largest nonzero coefficient support index. For M>1,
  choose grid r=1/M (h=Q/M<Q); every nonzero smaller frequency is
  nonresonant because 0<m/M<1, and nonzero larger frequencies do
  not exist. For M=1 choose r=0, same isolation. Therefore
  H_r=b_M P(My), atom mass |b_M|^p M_p/M>0 since b_M≠0 and prior
  M_p>0. All other atom masses nonnegative. This removes explicit
  positivity assumption from normalized LP endpoint, replacing it
  with natural nontrivial signed finite coefficient family.
  No sign restriction, no accidental cancellation issue. The two
  printed endpoint axioms standard three, strict fresh exit0.
  All 72 recursive closure source hashes for complete 9-file
  actual-finite-mode-r26-stage checked exact against fresh neutral
  copies and prior independent artifacts (no mismatch, no author
  .olean newly reused). This verifies both raw and normalized actual
  finite mixed-mode LP limits, not infinite-mode or full probability
  measure wrappers beyond the proved test functionals.
* R26 final genuine actual global finite mixed-mode Measure wrapper
  SHA797a1657…5da99 independently strict exit0, three printed endpoints.
  Actual Measure ℝ n|Σ b_m E_n(mx)|^p on (0,1] for n≥2,
  zero for exceptional n<2. Grid atom measure sum of nonnegative
  actual local profile mass Dirac, allows zero masses (no artificial
  normalization at absent roots). IsFiniteMeasure each, nontrivial
  coefficients imply true IsProbabilityMeasure of limiting atom
  law and eventually of actual finite-n normalized law, proved
  via positive limiting total mass. Generic periodicMeasureBL
  sSup bounded and nonempty; exact positive-scalar sup product
  connects actual measure-integral norm multiplied by n to previous
  raw or normalized discrepancy endpoints, for fixed finite positive
  modes dividing common Q>0, arbitrary signed coefficients,
  real p>2, n=Qk+j and either norm budget. Normalized nontrivial
  family only. This fully proves exact finite-mode actual raw and
  normalized LP on genuine Lean measures, not unrestricted real-line
  BL, not uniform Q or growing/infinite support. The circle is
  represented by period-one tests, so 0 and1 identified. All 73
  recursive closure source hashes from updated 10-source stage
  matched existing neutral exact artifacts/fresh copies; no mismatch,
  no new author .olean reused. No external publication.
