/- SPDX-License-Identifier: MIT -/
import GeneralLpKernel
import GeneralLpTail

set_option warningAsError true
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global Stein61AlmostEverywhere

theorem cosTailError_periodic_exact (n : ℕ) : Function.Periodic (cosTailError n) 1 := by
  intro x
  unfold cosTailError
  rw [cosHarmonic_periodic n, show Real.pi*(x+1)=Real.pi*x+Real.pi by ring, Real.sin_add_pi,abs_neg]

theorem cosTailError_add_int (n : ℕ) (x : ℝ) (k : ℤ) :
    cosTailError n (x+k)=cosTailError n x := by
  simpa only [mul_one] using ((cosTailError_periodic_exact n).int_mul k) x

theorem cosTailError_neg (n : ℕ) (x : ℝ) :
    cosTailError n (-x)=cosTailError n x := by
  unfold cosTailError
  have hc : cosHarmonic n (-x)=cosHarmonic n x := by
    unfold cosHarmonic
    apply Finset.sum_congr rfl
    intro k _
    rw [show 2*Real.pi*(-x)*((k+1:ℕ):ℝ) = -(2*Real.pi*x*((k+1:ℕ):ℝ)) by ring,Real.cos_neg]
  rw [hc,mul_neg,Real.sin_neg,abs_neg]

theorem cosTailError_nonresonant_copy {x : ℝ} (hx : Real.sin (Real.pi*x) ≠ 0)
    {z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => cosTailError n (z n)) atTop (𝓝 0) := by
  unfold cosTailError
  let d := |Real.sin (Real.pi*x)| / 2
  have hd : 0 < d := half_pos (abs_pos.mpr hx)
  have hc : Continuous (fun y : ℝ => |Real.sin (Real.pi*y)|) := by fun_prop
  have hs : ∀ᶠ n in atTop, d < |Real.sin (Real.pi*z n)| :=
    (hc.continuousAt.tendsto.comp hz).eventually (lt_mem_nhds (by change d < |Real.sin (Real.pi*x)|; unfold d; linarith [abs_pos.mpr hx]))
  have hb : ∀ᶠ n in atTop,
      |cosHarmonic n (z n) + Real.log (2*|Real.sin (Real.pi*z n)|)| ≤
        (Real.pi/(2*d)) / ((n : ℝ)+1) := by
    filter_upwards [hs, eventually_ge_atTop 1] with n hn h1
    have hsin := Real.sin_le (show 0 ≤ Real.pi * circleGap (z n) by
      exact mul_nonneg Real.pi_pos.le (circleGap_bounds _).1)
    rw [← Stein61Global.abs_sin_eq_sin_circleGap] at hsin
    have hg : 0 < circleGap (z n) := by
      by_contra! h
      have := mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le h
      linarith
    have h := (cosHarmonic_logSin_two_regimes n (by omega) (z n) hg).1
    refine h.trans ?_
    push_cast
    rw [div_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hnd : 0 ≤ (n : ℝ)+1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right (show d ≤ Real.pi*circleGap (z n) by linarith) hnd]
  have hlim : Tendsto (fun n : ℕ => (Real.pi/(2*d)) / ((n : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using hb) hlim


/-- One frequency's microscopic limit is nonzero only when the center is resonant. -/
def localModeProfile (m : ℕ) (r y : ℝ) : ℝ := by
  classical
  exact if ((m:ℝ)+1)*r ∈ Set.range (Int.cast : ℤ → ℝ) then
    cosTailErrorProfile (((m:ℝ)+1)*y) else 0

theorem cosTailError_dilated_local_tendsto (m : ℕ) (r y : ℝ) (hy : y ≠ 0) :
    Tendsto (fun n : ℕ => cosTailError n (((m:ℝ)+1)*(r+y/(n:ℝ)))) atTop
      (𝓝 (localModeProfile m r y)) := by
  classical
  unfold localModeProfile
  by_cases hr : ((m:ℝ)+1)*r ∈ Set.range (Int.cast : ℤ → ℝ)
  · rw [if_pos hr]
    obtain ⟨k,hk⟩ := hr
    have hmy : ((m:ℝ)+1)*y ≠ 0 := mul_ne_zero (by positivity) hy
    apply (cosTailError_scaled_tendsto (((m:ℝ)+1)*y) hmy).congr
    intro n
    rw [show ((m:ℝ)+1)*(r+y/(n:ℝ)) = (((m:ℝ)+1)*y)/(n:ℝ)+(k:ℝ) by rw [hk]; ring,
      cosTailError_add_int]
  · rw [if_neg hr]
    have hs : Real.sin (Real.pi*(((m:ℝ)+1)*r)) ≠ 0 := by
      intro h
      obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp h
      exact hr ⟨k, by apply mul_right_cancel₀ Real.pi_ne_zero; linarith⟩
    apply cosTailError_nonresonant_copy hs
    have h := (tendsto_const_nhds (x:=y)).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
    have h' := h.const_add r |>.const_mul ((m:ℝ)+1)
    simpa only [add_zero] using h'

def centeredPrefixProfile (M : ℕ) (r y : ℝ) : ℝ :=
  -(4/Real.pi)*∑ m ∈ Finset.range M, sineWeight m*localModeProfile m r y

/-- Actual finite prefix at each fixed real center and nonzero rescaled coordinate. -/
theorem centeredErrorPrefix_local_tendsto (M : ℕ) (r y : ℝ) (hy : y ≠ 0) :
    Tendsto (fun n : ℕ => centeredErrorPrefix n M (r+y/(n:ℝ))) atTop
      (𝓝 (centeredPrefixProfile M r y)) := by
  unfold centeredErrorPrefix centeredPrefixProfile
  exact (tendsto_finsetSum (Finset.range M) (fun m _ =>
    (cosTailError_dilated_local_tendsto m r y hy).const_mul (sineWeight m))).const_mul _

#print axioms cosTailError_dilated_local_tendsto
#print axioms centeredErrorPrefix_local_tendsto
end SineSquareTail
