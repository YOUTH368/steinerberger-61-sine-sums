/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticFullWeightedConvergence
import SingleModeActualFirstMoment
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace NormalizedQuarticGap
open SineResonance SineSquareTail Stein61Rate SingleModeSuperquadratic

def scalarWeightedQuartic : ℝ := ∫ y,|y| * |cosTailErrorProfile y|^4

theorem scalarWeightedQuartic_nonneg : 0 ≤ scalarWeightedQuartic := by
  unfold scalarWeightedQuartic
  exact integral_nonneg (fun _=>by positivity)

theorem scalarWeightedQuartic_integrable :
    Integrable (fun y=>|y| * |cosTailErrorProfile y|^4) := by
  simpa only [Real.rpow_ofNat] using singleMode_actualProfile_firstMoment_integrable 4 (by norm_num)

theorem profile_modeWeightedFour_scaling (k : ℕ) (hk:0 < k) :
    (fun y=>|y| * |positiveProfile k y|^4) =
      fun y=>(k:ℝ)⁻¹ * (|((k:ℝ)*y)| * |cosTailErrorProfile ((k:ℝ)*y)|^4) := by
  funext y
  unfold positiveProfile
  simp only [abs_neg,abs_mul,abs_of_pos (by exact_mod_cast hk : 0 < (k:ℝ))]
  field_simp [show (k:ℝ)≠0 by exact_mod_cast hk.ne']

theorem profile_modeWeightedFour_integrable (k : ℕ) (hk:0 < k) :
    Integrable (fun y=>|y| * |positiveProfile k y|^4) := by
  rw [profile_modeWeightedFour_scaling k hk]
  exact ((integrable_comp_mul_left_iff _ (R:=(k:ℝ)) (by exact_mod_cast hk.ne')).2
    scalarWeightedQuartic_integrable).const_mul _

theorem profile_modeWeightedFour_integral (k : ℕ) (hk:0 < k) :
    (∫ y,|y| * |positiveProfile k y|^4)=scalarWeightedQuartic/(k:ℝ)^2 := by
  rw [profile_modeWeightedFour_scaling k hk,integral_const_mul]
  rw [Measure.integral_comp_mul_left (fun y=>|y| * |cosTailErrorProfile y|^4),
    abs_of_pos (inv_pos.mpr (by exact_mod_cast hk)),smul_eq_mul]
  unfold scalarWeightedQuartic
  ring

theorem resPrefixWeightedFour_integral_le (q N : ℕ) (hq : 0 < q) :
    (∫ y,|y| * |finiteResProfile (prefixModes N) (fullResWeight q) y|^4) ≤ scalarWeightedQuartic := by
  let S := prefixModes N
  let U := scalarWeightedQuartic
  let f : ℝ→ℝ := fun y=>|y| * |finiteResProfile S (fullResWeight q) y|^4
  let g : ℝ→ℝ := fun y=>∑ k∈S,fullResWeight q k*(|y| * |positiveProfile k y|^4)
  have hU : 0 ≤ U := scalarWeightedQuartic_nonneg
  have hI : ∀ k∈S,Integrable (fun y=>fullResWeight q k*(|y| * |positiveProfile k y|^4)) :=
    fun k hk=>(profile_modeWeightedFour_integrable k ((prefixModes_mem _ _).1 hk |>.1)).const_mul _
  have hg : Integrable g := integrable_finsetSum S hI
  have hfg (y : ℝ) : f y ≤ g y := by
    have h := mul_le_mul_of_nonneg_left (resPrefix_jensen q N 4 hq (by decide) y) (abs_nonneg y)
    unfold f g
    refine h.trans_eq ?_
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    ring
  have hfmeas : Measurable f := by
    unfold f
    simp_rw [finiteResProfile_eq_positive_sum,positiveProfile]
    have h := cosTailErrorProfile_measurable
    fun_prop
  have hf : Integrable f := hg.mono' hfmeas.aestronglyMeasurable
    (Eventually.of_forall (fun y=>by rw [Real.norm_eq_abs,abs_of_nonneg (by unfold f; positivity)]; exact hfg y))
  have h := integral_mono hf hg hfg
  change (∫ y,f y) ≤ scalarWeightedQuartic
  refine h.trans ?_
  unfold g
  rw [integral_finsetSum S hI]
  simp_rw [integral_const_mul]
  calc
    _ ≤ ∑ k∈S,fullResWeight q k*U := by
      apply sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_left _ (fullResWeight_nonneg _ _ hq)
      rw [profile_modeWeightedFour_integral k ((prefixModes_mem _ _).1 hk |>.1)]
      apply div_le_self hU
      have hkR : (1:ℝ) ≤ k := by exact_mod_cast (prefixModes_mem _ _).1 hk |>.1
      nlinarith
    _=(∑ k∈S,fullResWeight q k)*U := by rw [Finset.sum_mul]
    _ ≤ 1*U := by
      apply mul_le_mul_of_nonneg_right _ hU
      have hmass:=prefixCoeffMass_le_one q N hq
      unfold finiteModeCoeffMass at hmass
      simp_rw [abs_of_nonneg (fullResWeight_nonneg _ _ hq)] at hmass
      exact hmass
    _=_ := one_mul _

theorem truncatedFirst_weighted_cap (M q : ℕ) (hq:0 < q) (C : ℝ)
    (hC : scalarWeightedQuartic ≤ C) :
    truncatedFirst M q ≤ C*(qWeightMass q)^4/(q:ℝ)^2 := by
  rw [truncatedFirst_scaling M q hq]
  have h := (resPrefixWeightedFour_integral_le q (M/q) hq).trans hC
  calc
    _ ≤ (qWeightMass q)^4/(q:ℝ)^2*C :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

#print axioms profile_modeWeightedFour_integral
#print axioms resPrefixWeightedFour_integral_le
#print axioms truncatedFirst_weighted_cap
end NormalizedQuarticGap
