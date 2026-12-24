/- SPDX-License-Identifier: MIT -/
import ActualQuarticNormalizedAlgebra
import QuarticTupleAtomSummability
import MovingRingActualProbabilityMeasures
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory Finset
open scoped Topology BigOperators
namespace SineSquareTail
open SineMovingRing SineGeneralP
def quarticAtomMajorant (m : QuartetIndex) : ℝ :=
  quartetLimitConst*min ((m 0:ℝ)+1) ((m 1:ℝ)+1)
theorem quarticAtomMajorant_summable :
    Summable (fun m=>quarticActualCoeff m*quarticAtomMajorant m) := by
  simp_rw [quarticActualCoeff_eq_quartetCoeff,quarticAtomMajorant]
  apply (quartet_weighted_min_summable.mul_left quartetLimitConst).congr
  intro m
  ring
theorem quarticAtomMajorant_bound (m : QuartetIndex) (ψ : ℝ→ℝ) (hb : ∀x,|ψ x|≤1) :
    |quartetAtomTest m ψ|≤quarticAtomMajorant m := by
  have h := quartetLimitTest_abs_le (quartetFrequencies m) (fun _i=>Nat.succ_pos _) ψ hb
  simpa only [quartetAtomTest,quartetLimitTest,quartetFrequencies,quarticAtomMajorant,Nat.cast_add,Nat.cast_one] using h
theorem quartic_atom_cutoff (M : ℕ) (ψ : ℝ→ℝ) (hc : Continuous ψ)
    (hper : Function.Periodic ψ 1) (hb : ∀x,|ψ x|≤1) (hl : ∀x y,|ψ x-ψ y|≤|x-y|) :
    |actualQuarticAtomTest ψ-actualQuarticPrefixAtomTest M ψ|≤quarticMajorantTail quarticAtomMajorant M := by
  have hF := actualQuartic_full_atom_eq ψ hc hper hb hl
  have hP := quartetPrefix_atom_eq_of_bound M ψ hc hper hb quarticActualMajorant
    (fun n hn m=>quartetActualScaledDiff_bound n hn m ψ hc hper hb hl)
  rw [hF.2,hP,←quartic_tsum_tail_eq hF.1 M]
  let f : QuartetIndex→ℝ := fun m=>if m∈quartetBox M then 0 else quarticActualCoeff m*quartetAtomTest m ψ
  let g : QuartetIndex→ℝ := fun m=>if m∈quartetBox M then 0 else quarticActualCoeff m*quarticAtomMajorant m
  have hg : Summable g := by
    apply quarticAtomMajorant_summable.norm.of_norm_bounded
    intro m
    by_cases hm : m∈quartetBox M
    · simp [g,hm]
      positivity
    · simp [g,hm]
  have hle : ∀m,‖f m‖≤g m := by
    intro m
    by_cases hm : m∈quartetBox M
    · simp [f,g,hm]
    · simp only [f,g,hm,if_false,Real.norm_eq_abs,abs_mul,abs_of_nonneg (quarticActualCoeff_nonneg m)]
      exact mul_le_mul_of_nonneg_left (quarticAtomMajorant_bound m ψ hb) (quarticActualCoeff_nonneg m)
  have hf := hg.of_norm_bounded hle
  change |∑' m,f m|≤∑' m,g m
  exact (norm_tsum_le_tsum_norm hf.norm |>.trans (Summable.tsum_le_tsum hle hf.norm hg)) 
theorem quartic_full_scaled_uniform_bound (n : ℕ) (hn : 2≤n) (ψ : ℝ→ℝ) (hc : Continuous ψ)
    (hper : Function.Periodic ψ 1) (hb : ∀x,|ψ x|≤1) (hl : ∀x y,|ψ x-ψ y|≤|x-y|) :
    |quarticActualScaledDiff n ψ|≤∑' m,quarticActualCoeff m*quarticActualMajorant m := by
  have hF := actualQuartic_full_scaled_eq n hn ψ hc hper hb hl
  rw [hF.2,←Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm hF.1.norm).trans
  apply Summable.tsum_le_tsum _ hF.1.norm quarticActualMajorant_summable
  intro m
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (quarticActualCoeff_nonneg m)]
  exact mul_le_mul_of_nonneg_left (quartetActualScaledDiff_bound n hn m ψ hc hper hb hl) (quarticActualCoeff_nonneg m)
theorem quartic_prefix_scaled_uniform_bound (n M : ℕ) (hn : 2≤n) (ψ : ℝ→ℝ) (hc : Continuous ψ)
    (hper : Function.Periodic ψ 1) (hb : ∀x,|ψ x|≤1) (hl : ∀x y,|ψ x-ψ y|≤|x-y|) :
    |quarticPrefixScaledDiff n M ψ|≤∑' m,quarticActualCoeff m*quarticActualMajorant m := by
  have hB : ∀k≥2,∀m,|quartetScaledDiff k m ψ|≤quarticActualMajorant m :=
    fun k hk m=>quartetActualScaledDiff_bound k hk m ψ hc hper hb hl
  rw [quarticPrefixScaledDiff_eq_sum n M hn ψ hc hper hb _ hB]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum (fun m _=>?_)).trans (quarticActualMajorant_summable.sum_le_tsum _ (fun m _=>?_))
  · rw [abs_mul,abs_of_nonneg (quarticActualCoeff_nonneg m)]
    exact mul_le_mul_of_nonneg_left (hB n hn m) (quarticActualCoeff_nonneg m)
  · exact mul_nonneg (quarticActualCoeff_nonneg m) ((abs_nonneg _).trans (hB n hn m))
theorem quartic_prefix_atom_uniform_bound (M : ℕ) (ψ : ℝ→ℝ) (hc : Continuous ψ)
    (hper : Function.Periodic ψ 1) (hb : ∀x,|ψ x|≤1) (hl : ∀x y,|ψ x-ψ y|≤|x-y|) :
    |actualQuarticPrefixAtomTest M ψ|≤∑' m,quarticActualCoeff m*quarticAtomMajorant m := by
  rw [quartetPrefix_atom_eq_of_bound M ψ hc hper hb quarticActualMajorant
    (fun n hn m=>quartetActualScaledDiff_bound n hn m ψ hc hper hb hl)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum (fun m _=>?_)).trans (quarticAtomMajorant_summable.sum_le_tsum _ (fun m _=>?_))
  · rw [abs_mul,abs_of_nonneg (quarticActualCoeff_nonneg m)]
    exact mul_le_mul_of_nonneg_left (quarticAtomMajorant_bound m ψ hb) (quarticActualCoeff_nonneg m)
  · exact mul_nonneg (quarticActualCoeff_nonneg m) ((abs_nonneg _).trans (quarticAtomMajorant_bound m ψ hb))

#print axioms quartic_atom_cutoff
#print axioms quartic_full_scaled_uniform_bound
#print axioms quartic_prefix_scaled_uniform_bound
#print axioms quartic_prefix_atom_uniform_bound
end SineSquareTail
