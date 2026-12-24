/- SPDX-License-Identifier: MIT -/
import OneModeActualMaxBL
import Mathlib.MeasureTheory.Measure.OpenPos
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter
open scoped Topology Interval
namespace SingleModeSuperquadratic
open SineSquareTail Stein61Rate

theorem oneModeProfileMass_pos (p : ℝ) (hp : 2<p) : 0<oneModeProfileMass p := by
  obtain ⟨y,hy,hyP⟩ : ∃ y : ℝ,y≠0 ∧ cosTailErrorProfile y≠0 := by
    by_contra! h
    have hd := actualProfile_hasDerivAt 1 one_ne_zero
    have he : cosTailErrorProfile =ᶠ[𝓝 (1:ℝ)] fun _=>0 := by
      filter_upwards [isOpen_ne.eventually_mem (show (1:ℝ)≠0 by norm_num)] with z hz
      exact h z hz
    have hz := hd.congr_of_eventuallyEq he.symm
    have hzero := hz.unique (hasDerivAt_const (1:ℝ) (0:ℝ))
    norm_num [Real.cos_two_pi] at hzero
  unfold oneModeProfileMass
  rw [integral_pos_iff_support_of_nonneg (fun _=>Real.rpow_nonneg (abs_nonneg _) _) (profile_power_integrable p (by linarith))]
  apply Measure.measure_pos_of_mem_nhds volume (x:=y)
  have hc : ContinuousAt (fun z=>|cosTailErrorProfile z|^p) y := by
    unfold ContinuousAt
    exact (Real.continuousAt_rpow_const (|cosTailErrorProfile y|) p (Or.inr (by linarith))).tendsto.comp
      ((actualProfile_hasDerivAt y hy).continuousAt.abs).tendsto
  have hpos : 0< |cosTailErrorProfile y|^p := Real.rpow_pos_of_pos (abs_pos.mpr hyP) _
  filter_upwards [hc.eventually (Ioi_mem_nhds hpos)] with z hz
  exact ne_of_gt hz

theorem oneModeActualMaxBL_tendsto (p : ℝ) (hp : 2<p) :
    Tendsto (fun n : ℕ=>(n:ℝ)*oneModeMaxBL n p) atTop
      (𝓝 (oneModeProfileMass p/2+∫ y,|y| * |cosTailErrorProfile y|^p)) := by
  have hm := oneModeActualCircleMass_first_correction p hp
  simp_rw [←halfMass_eq_circle] at hm
  have hM := oneModeProfileMass_pos p hp
  have hle : ∀ᶠ n : ℕ in atTop, halfMass n p≤oneModeProfileMass p := by
    filter_upwards [(tendsto_order.1 hm).2 0 (by linarith),eventually_ge_atTop (2:ℕ)] with n hn hn2
    have hn0 : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
    by_contra! hbad
    have hh := mul_pos hn0 (sub_pos.mpr hbad)
    linarith
  have ht := oneModeActualCircleMoment_tendsto p hp
  have h := hm.neg.add ht
  rw [neg_div,neg_neg] at h
  apply h.congr'
  filter_upwards [hle,eventually_ge_atTop (2:ℕ)] with n hn hn2
  rw [oneModeMaxBL_exact_of_mass_le n hn2 p hp hn]
  unfold halfMoment
  ring

#print axioms oneModeActualMaxBL_tendsto
end SingleModeSuperquadratic
