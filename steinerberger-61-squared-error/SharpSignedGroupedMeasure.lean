/- SPDX-License-Identifier: MIT -/
import SharpSignedGroupedKernel
import SharpSignedActualMeasure
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ENNReal
namespace SineSharpLower
open SineSquareTail

/-- Genuine positive recombined atomic target measure for arbitrary
signed weights. For absolutely summable b, every grouped mass has
already been proved nonnegative. Thus ofReal does not clip negative
terms: all contributions at the same point are first combined. -/
def signedGroupedGridMeasure (b : ℕ→ℝ) : Measure ℝ :=
  Measure.sum (fun r : GroupedGridPoint=>
    ENNReal.ofReal (groupedSignedMass b r) • Measure.dirac r.1)

theorem signedGroupedGridMeasure_finite (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|)) :
    IsFiniteMeasure (signedGroupedGridMeasure b) := by
  refine ⟨?_⟩
  unfold signedGroupedGridMeasure
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  have hs : Summable (groupedSignedMass b) := (groupedSignedMass_abs_summable b hb).of_abs
  rw [← ENNReal.ofReal_tsum_of_nonneg (groupedSignedMass_kernel_nonneg b hb) hs]
  exact ENNReal.ofReal_lt_top

/-- Exact signed functional equality with a genuine nonnegative measure,
for every bounded real test, with no log-moment assumption. -/
theorem signedGroupedGridMeasure_integral (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|))
    (ψ : ℝ→ℝ) (G : ℝ) (hG : 0≤G) (hψ : ∀ x, |ψ x|≤G) :
    (∫ x,ψ x ∂signedGroupedGridMeasure b)=squareGridEval b ψ := by
  unfold signedGroupedGridMeasure
  rw [integral_sum_dirac (fun _=>ENNReal.ofReal_ne_top)]
  simp_rw [ENNReal.toReal_ofReal (groupedSignedMass_kernel_nonneg b hb _),smul_eq_mul]
  exact (signedGridEval_eq_grouped_tsum b hb ψ G hG hψ).symm

theorem signedGroupedGridMeasure_atom (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|))
    (r : GroupedGridPoint) :
    (signedGroupedGridMeasure b).real {r.1}=groupedSignedMass b r := by
  classical
  unfold signedGroupedGridMeasure
  rw [measureReal_def,Measure.sum_apply _ (MeasurableSet.singleton _)]
  simp only [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ (MeasurableSet.singleton _)]
  rw [tsum_eq_single r]
  · simp [Set.indicator_of_mem,ENNReal.toReal_ofReal (groupedSignedMass_kernel_nonneg b hb r)]
  · intro s hs
    have hne : s.1≠r.1 := fun h=>hs (Subtype.ext h)
    rw [Set.indicator_of_notMem (by simpa only [Set.mem_singleton_iff] using hne),mul_zero]

/-- No mass outside the countable rational grid support. -/
theorem signedGroupedGridMeasure_supported (b : ℕ→ℝ) :
    signedGroupedGridMeasure b (Set.range squareGridPoint)ᶜ=0 := by
  unfold signedGroupedGridMeasure
  rw [Measure.sum_apply_of_countable,ENNReal.tsum_eq_zero]
  intro r
  rw [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply,Set.indicator_of_notMem (by exact fun hn=>hn r.2),mul_zero]

/-- The signed-weight functional norm is exactly a genuine BL measure
distance, now without any positivity assumption on the weights. -/
def signedWeightedBLNormMeasure (b : ℕ→ℝ) (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ ψ : ℝ→ℝ, BLAdmissible ψ ∧
    r=|(∫ x,ψ x ∂signedTailSquareMeasure b n)-
      (∫ x,ψ x ∂signedGroupedGridMeasure b)|}

theorem signedWeightedBLNormMeasure_eq (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|)) (n : ℕ) :
    signedWeightedBLNormMeasure b n=signedBLNorm b n := by
  unfold signedWeightedBLNormMeasure signedBLNorm signedBLValues
  congr 1
  ext r
  constructor
  · rintro ⟨ψ,hψ,hr⟩
    refine ⟨ψ,hψ,?_⟩
    rw [hr,signedTailSquareMeasure_integral b hb n ψ,
      signedGroupedGridMeasure_integral b hb ψ 1 zero_le_one (blAdmissible_unit ψ hψ).2.2]
    rfl
  · rintro ⟨ψ,hψ,hr⟩
    refine ⟨ψ,hψ,?_⟩
    rw [signedTailSquareMeasure_integral b hb n ψ,
      signedGroupedGridMeasure_integral b hb ψ 1 zero_le_one (blAdmissible_unit ψ hψ).2.2]
    exact hr

/-- Exact BL distance asymptotics for the actual nonnegative density
measure of an arbitrary real signed coefficient sequence and its
positive, distinct-rational-atom weak limit. -/
theorem signed_weighted_measure_BL_exact_limit (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|))
    (hLb : Summable (fun i=>|b i| *Real.log ((i:ℝ)+1))) :
    Tendsto (fun n : ℕ=>blScale n*signedWeightedBLNormMeasure b n) atTop
      (𝓝 (signedBLConstant b)) := by
  simp_rw [signedWeightedBLNormMeasure_eq b hb]
  exact signed_BL_norm_exact_limit b hb hLb

#print axioms signedGroupedGridMeasure_finite
#print axioms signedGroupedGridMeasure_integral
#print axioms signedGroupedGridMeasure_atom
#print axioms signedGroupedGridMeasure_supported
#print axioms signed_weighted_measure_BL_exact_limit
end SineSharpLower
