/- SPDX-License-Identifier: MIT -/
import GeneralPDenominator
set_option warningAsError true
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace SineGeneralP

/-- Hölder control of the L¹ difference of the two p-power densities.
This is stated for arbitrary real Lp functions so it applies to scaled
actual errors and their finite-mode truncations. -/
theorem power_density_comparison {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 1 < p) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ) :
    ∫ x, abs (|f x|^p-|g x|^p) ∂μ ≤
      p*(∫ x, |f x-g x|^p ∂μ)^(1/p)*
        (∫ x, (|f x|+|g x|)^p ∂μ)^((p-1)/p) := by
  let q := p/(p-1)
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p-1 := by linarith
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  let _ := hpq.ennrealOfReal
  let a (x : α) := |f x-g x|
  let b (x : α) := |f x|+|g x|
  let c (x : α) := b x^(p-1)
  have ha : MemLp a (ENNReal.ofReal p) μ := by
    simpa [a,Real.norm_eq_abs,Pi.sub_apply] using (hf.sub hg).norm
  have hb : MemLp b (ENNReal.ofReal p) μ := by
    change MemLp ((fun x => |f x|) + fun x => |g x|) (ENNReal.ofReal p) μ
    simpa [Real.norm_eq_abs] using hf.norm.add hg.norm
  have hb0 (x : α) : 0 ≤ b x := by dsimp [b]; positivity
  have hc : MemLp c (ENNReal.ofReal q) μ := by
    have h := hb.norm_rpow_div (ENNReal.ofReal (p-1))
    rw [ENNReal.toReal_ofReal hp1.le,← ENNReal.ofReal_div_of_pos hp1] at h
    simpa [c,q,Real.norm_of_nonneg (hb0 _)] using h
  have hpoint (x : α) : abs (|f x|^p-|g x|^p) ≤ p*a x*c x := by
    have hx : |f x| ∈ Set.Icc 0 (b x) := ⟨abs_nonneg _,by dsimp [b]; linarith [abs_nonneg (g x)]⟩
    have hy : |g x| ∈ Set.Icc 0 (b x) := ⟨abs_nonneg _,by dsimp [b]; linarith [abs_nonneg (f x)]⟩
    have h := real_rpow_difference_le hp.le hx hy
    have hdiff : abs (|f x|-|g x|) ≤ a x := abs_abs_sub_abs_le_abs_sub _ _
    calc
      _ ≤ p*(b x)^(p-1)*abs (|f x|-|g x|) := h
      _ ≤ p*(b x)^(p-1)*a x := mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = _ := by dsimp [c]; ring
  have hA (x : α) : 0 ≤ a x := abs_nonneg _
  have hC (x : α) : 0 ≤ c x := by dsimp [c]; positivity
  have hProd : Integrable (fun x => a x*c x) μ := by
    change Integrable (a*c) μ
    exact ha.integrable_mul hc
  have hProdP := hProd.const_mul p
  have hiF : Integrable (fun x => |f x|^p) μ := by
    have h := hf.integrable_norm_rpow (by simpa [ENNReal.ofReal_eq_zero] using hp0) ENNReal.ofReal_ne_top
    simpa [Real.norm_eq_abs,ENNReal.toReal_ofReal hp0.le] using h
  have hiG : Integrable (fun x => |g x|^p) μ := by
    have h := hg.integrable_norm_rpow (by simpa [ENNReal.ofReal_eq_zero] using hp0) ENNReal.ofReal_ne_top
    simpa [Real.norm_eq_abs,ENNReal.toReal_ofReal hp0.le] using h
  have hi : Integrable (fun x => abs (|f x|^p-|g x|^p)) μ := by
    simpa [Pi.sub_apply,Real.norm_eq_abs] using (hiF.sub hiG).norm
  have h0 : (∫ x, abs (|f x|^p-|g x|^p) ∂μ) ≤ ∫ x, p*(a x*c x) ∂μ :=
    integral_mono_ae hi hProdP (Filter.Eventually.of_forall fun x => by simpa [mul_assoc] using hpoint x)
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Filter.Eventually.of_forall hA) (Filter.Eventually.of_forall hC) ha hc
  rw [integral_const_mul] at h0
  have hq : q = p/(p-1) := rfl
  have hq' : (p-1)*q=p := by rw [hq]; field_simp
  have h1q : 1/q=(p-1)/p := by rw [hq]; field_simp
  have hpow (x : α) : c x^q = b x^p := by
    dsimp [c]
    rw [← Real.rpow_mul (hb0 x),hq']
  rw [show (fun x => c x^q) = (fun x => b x^p) from funext hpow,h1q] at hHolder
  calc
    _ ≤ p*(∫ x, a x*c x ∂μ) := h0
    _ ≤ p*((∫ x, a x^p ∂μ)^(1/p)*(∫ x, b x^p ∂μ)^((p-1)/p)) :=
      mul_le_mul_of_nonneg_left hHolder hp0.le
    _ = _ := by dsimp [a,b]; ring

#print axioms power_density_comparison
end SineGeneralP
