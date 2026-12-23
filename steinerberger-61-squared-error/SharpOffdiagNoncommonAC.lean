/- SPDX-License-Identifier: MIT -/
import SharpOffdiagLocalACJoined
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set intervalIntegral
namespace SineSharpLower

/-- A bounded Lipschitz test at a simple pole. Unlike at a common root, no
vanishing test value is needed. -/
theorem oscillatory_noncommon_root_test (ψ q : ℝ→ℝ) (L : NNReal)
    (r a b ω φ A B G : ℝ) (hra : r<a) (hab : a≤b) (hb : b-r≤1) (hω : ω≠0)
    (hA : 0≤A) (hB : 0≤B) (hG : 0≤G) (hψ : LipschitzWith L ψ)
    (hψval : ∀ x∈Icc a b, |ψ x|≤G)
    (hq : AbsolutelyContinuousOnInterval q a b)
    (hqval : ∀ x∈Icc a b, |q x|≤A/(x-r))
    (hqder : ∀ᵐ x, x∈Ioc a b → |deriv q x|≤B/(x-r)^2) :
    |∫ x in a..b, (ψ x*q x)*Real.cos (ω*x+φ)|≤
      2*(G*A+(L:ℝ)*A+G*B)/(|ω| *(a-r)) := by
  have hψAC : AbsolutelyContinuousOnInterval ψ a b :=
    hψ.lipschitzOnWith.absolutelyContinuousOnInterval
  have hψder (x : ℝ) : |deriv ψ x|≤(L:ℝ) := by
    simpa only [Real.norm_eq_abs] using (norm_deriv_le_of_lipschitz (x₀:=x) hψ)
  have hC : 0≤G*A+(L:ℝ)*A+G*B := by positivity
  apply oscillatory_pole_bound (fun x=>ψ x*q x) r a b ω φ _ hra hab hω hC (hψAC.fun_mul hq)
  · intro x hx
    have hxR : 0<x-r := sub_pos.mpr (hra.trans_le hx.1)
    rw [abs_mul]
    calc
      _ ≤ G*(A/(x-r)) := mul_le_mul (hψval x hx) (hqval x hx) (abs_nonneg _) hG
      _ = G*A/(x-r) := by ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hxR.le
        nlinarith [mul_nonneg (show 0≤(L:ℝ) by positivity) hA,mul_nonneg hG hB]
  · filter_upwards [hψAC.ae_differentiableAt,hq.ae_differentiableAt,hqder] with x hψD hqD hqD' hx
    have hxI : x∈Icc a b := Ioc_subset_Icc_self hx
    have hxU : x∈uIcc a b := by simpa [uIcc_of_le hab] using hxI
    have hxR : 0<x-r := sub_pos.mpr (hra.trans hx.1)
    have hx1 : x-r≤1 := by linarith [hx.2]
    have hD := (hψD hxU).hasDerivAt.mul (hqD hxU).hasDerivAt
    change |deriv (ψ*q) x|≤_
    rw [hD.deriv]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    calc
      _ ≤ (L:ℝ)*(A/(x-r)) + G*(B/(x-r)^2) := by
        exact add_le_add (mul_le_mul (hψder x) (hqval x hxI) (abs_nonneg _) (by positivity))
          (mul_le_mul (hψval x hxI) (hqD' hx) (abs_nonneg _) hG)
      _ ≤ (L:ℝ)*(A/(x-r)^2) + G*(B/(x-r)^2) := by
        apply add_le_add _ le_rfl
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply div_le_div_of_nonneg_left hA (by positivity)
        nlinarith [mul_nonneg hxR.le (sub_nonneg.mpr hx1)]
      _ ≤ _ := by
        rw [← mul_div_assoc,← mul_div_assoc,← add_div]
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        nlinarith [mul_nonneg hG hA]

/-- Reciprocal-sine product when one sine is bounded below linearly in the
root distance t and the other stays bounded away from zero. Signs do not
matter. -/
theorem leadDen_noncommon_bounds (p q P Q x t : ℝ) (hp : 0≤p) (hq : 0≤q)
    (hP : 0<P) (hQ : 0<Q) (ht : 0<t) (ht1 : t≤1)
    (hsP : P*t≤|Real.sin (p*x)|) (hsQ : Q≤|Real.sin (q*x)|) :
    |leadDen p q x|≤(1/(P*Q))/t ∧
    |deriv (leadDen p q) x|≤(p/(P^2*Q)+q/(P*Q^2))/t^2 := by
  let s := |Real.sin (p*x)|
  let z := |Real.sin (q*x)|
  have hs : 0<s := (mul_pos hP ht).trans_le hsP
  have hz : 0<z := hQ.trans_le hsQ
  have hs0 : Real.sin (p*x)≠0 := abs_pos.mp hs
  have hz0 : Real.sin (q*x)≠0 := abs_pos.mp hz
  constructor
  · unfold leadDen
    rw [abs_inv,abs_mul]
    change (s*z)⁻¹≤_
    rw [← one_div]
    calc
      _ ≤ 1/((P*t)*Q) := one_div_le_one_div_of_le (by positivity) (mul_le_mul hsP hsQ hQ.le hs.le)
      _ = _ := by rw [div_div]; congr 1; ring
  · rw [(leadDen_hasDerivAt p q x hs0 hz0).deriv]
    refine (abs_sub _ _).trans ?_
    simp only [abs_neg,abs_div,abs_mul,abs_pow,abs_of_nonneg hp,abs_of_nonneg hq]
    change p*|Real.cos (p*x)|/(s^2*z)+q*|Real.cos (q*x)|/(s*z^2)≤_
    have hP2 : (P*t)^2≤s^2 := pow_le_pow_left₀ (by positivity) hsP _
    have hQ2 : Q^2≤z^2 := pow_le_pow_left₀ hQ.le hsQ _
    have hD1 := mul_le_mul hP2 hsQ hQ.le (sq_nonneg s)
    have hD2 := mul_le_mul hsP hQ2 (sq_nonneg Q) hs.le
    calc
      _ ≤ p/(s^2*z)+q/(s*z^2) := by
        apply add_le_add
        · apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith [mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (p*x)) hp]
        · apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith [mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (q*x)) hq]
      _ ≤ p/((P*t)^2*Q)+q/((P*t)*Q^2) :=
        add_le_add (div_le_div_of_nonneg_left hp (by positivity) hD1)
          (div_le_div_of_nonneg_left hq (by positivity) hD2)
      _ ≤ p/((P*t)^2*Q)+q/((P*t^2)*Q^2) := by
        apply add_le_add le_rfl _
        apply div_le_div_of_nonneg_left hq (by positivity)
        nlinarith [mul_le_mul_of_nonneg_left (mul_nonneg ht.le (sub_nonneg.mpr ht1)) (show 0≤P*Q^2 by positivity)]
      _ = _ := by field_simp [hP.ne',hQ.ne',ht.ne']

#print axioms oscillatory_noncommon_root_test
#print axioms leadDen_noncommon_bounds
end SineSharpLower
