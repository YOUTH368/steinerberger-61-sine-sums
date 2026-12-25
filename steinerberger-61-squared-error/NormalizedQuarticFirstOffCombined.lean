/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticActualFirstGridBridge
import NormalizedQuarticWeightedJensen
import NormalizedQuarticFirstOffRational
import QuarticFiniteDenominatorAggregates
import NormalizedQuarticWeightedScalarScaleExact
import NormalizedQuarticAllFirstDenomLimits
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace SineResonance
open SineSquareTail Stein61 Stein61Rate SingleModeSuperquadratic NormalizedQuarticGap QuarticProfiniteTransfer

/-- All non-origin reduced-denominator contributions to the actual finite
raw first moment total at most 1/50000, conditional only on the scalar
weighted quartic integral bound. The origin term is kept explicit. -/
theorem canonicalQuarticRawFirstMoment_off_cap (M : ℕ) (hM:1 ≤ M)
    (hC:scalarWeightedQuartic ≤ 1/5) :
    canonicalQuarticRawFirstMoment M ≤ truncatedFirst M 1 + 1/50000 := by
  have h1 : 1∈Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨le_rfl,hM⟩
  have he : (Finset.Icc 1 M).erase 1=Finset.Icc 2 M := by
    ext q
    simp only [Finset.mem_erase,Finset.mem_Icc]
    omega
  rw [canonicalQuarticRawFirstMoment_denominator,←Finset.sum_erase_add _ _ h1,
    he,finiteDenominatorAggregate_eq M 2 _ (truncatedFirst_zero M)]
  have ht := denominatorFirst_off_bound (truncatedFirst M) (fun q _=>by
    unfold truncatedFirst
    exact integral_nonneg (fun _=>by positivity))
    (fun q hq=>truncatedFirst_weighted_cap M q (by omega) _ hC)
  have hφ : Nat.totient 1=1 := by decide
  rw [hφ,Nat.cast_one,one_mul]
  linarith [ht.2]

/-- To finish the ultraweak scalar threshold in the normalized sum gap,
it now suffices to prove the sharp origin weighted moment <59/50000 and
the scalar weighted profile bound ≤1/5. -/
theorem canonicalQuarticRawFirstMoment_eventually_small
    (hC:scalarWeightedQuartic ≤ 1/5) (hOrigin:actualFirst 1 < 59/50000) :
    ∀ᶠ M in atTop,canonicalQuarticRawFirstMoment M ≤ 12/10000 := by
  have hm : ∀ᶠ M in atTop,truncatedFirst M 1 < 59/50000 :=
    (tendsto_order.1 truncatedFirst_tendsto_one).2 _ hOrigin
  filter_upwards [eventually_ge_atTop (1:ℕ),hm] with M hM h
  linarith [canonicalQuarticRawFirstMoment_off_cap M hM hC]

#print axioms canonicalQuarticRawFirstMoment_off_cap
#print axioms canonicalQuarticRawFirstMoment_eventually_small
end SineResonance

set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace SineResonance
open NormalizedQuarticGap

theorem scalarWeightedQuartic_le_fifth : scalarWeightedQuartic ≤ 1/5 :=
  scalarProfile_weighted_L4

theorem actualRawMoment_off_cap (M:ℕ) (hM:1 ≤ M) :
    canonicalQuarticRawFirstMoment M ≤ truncatedFirst M 1+1/50000 :=
  canonicalQuarticRawFirstMoment_off_cap M hM scalarWeightedQuartic_le_fifth

/-- The true non-origin contribution is nonnegative and uniformly at most
1/50000 for every nonempty actual Fourier prefix. -/
theorem actualRawMoment_off_difference (M : ℕ) (hM : 1 ≤ M) :
    0 ≤ canonicalQuarticRawFirstMoment M-truncatedFirst M 1 ∧
    canonicalQuarticRawFirstMoment M-truncatedFirst M 1 ≤ 1/50000 := by
  have hcap := actualRawMoment_off_cap M hM
  have hl : truncatedFirst M 1 ≤ canonicalQuarticRawFirstMoment M := by
    rw [canonicalQuarticRawFirstMoment_denominator]
    have hh := Finset.single_le_sum (f:=fun q=>(Nat.totient q:ℝ)*truncatedFirst M q)
      (fun q _=>mul_nonneg (Nat.cast_nonneg _) (by
        unfold truncatedFirst
        exact integral_nonneg (fun _=>by positivity))) (Finset.mem_Icc.mpr ⟨le_rfl,hM⟩)
    norm_num at hh
    exact hh
  exact ⟨sub_nonneg.mpr hl,by linarith⟩

theorem actualRawMoment_off_eventually :
    ∀ᶠ M in atTop, 0 ≤ canonicalQuarticRawFirstMoment M-truncatedFirst M 1 ∧
      canonicalQuarticRawFirstMoment M-truncatedFirst M 1 ≤ 1/50000 := by
  filter_upwards [eventually_ge_atTop (1:ℕ)] with M hM
  exact actualRawMoment_off_difference M hM

/-- Off-origin total of the actual full denominator profiles; no finite
cutoff or origin-moment assumption enters this bound. -/
theorem actualFirst_denominator_off_bound :
    Summable (fun k : ℕ=>(Nat.totient (k+2):ℝ)*actualFirst (k+2)) ∧
      denominatorAggregate actualFirst 2 ≤ 1/50000 := by
  apply denominatorFirst_off_bound
  · intro q _
    unfold actualFirst
    exact integral_nonneg (fun _=>by positivity)
  · intro q hq
    have hp : 0<q := by omega
    apply le_of_tendsto (truncatedFirst_tendsto q hp)
    exact Eventually.of_forall (fun M=>truncatedFirst_weighted_cap M q hp _ scalarWeightedQuartic_le_fifth)

theorem actualRawMoment_eventually_small_of_origin
    (hOrigin:actualFirst 1 < 59/50000) :
    ∀ᶠ M in atTop,canonicalQuarticRawFirstMoment M ≤ 12/10000 :=
  canonicalQuarticRawFirstMoment_eventually_small scalarWeightedQuartic_le_fifth hOrigin

#print axioms scalarWeightedQuartic_le_fifth
#print axioms actualRawMoment_off_cap
#print axioms actualRawMoment_off_difference
#print axioms actualRawMoment_off_eventually
#print axioms actualFirst_denominator_off_bound
#print axioms actualRawMoment_eventually_small_of_origin
end SineResonance
