/- SPDX-License-Identifier: MIT -/
import CriticalAmplitudeProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter
open scoped Interval NNReal
namespace CriticalOriginalConstant

/-- Explicit reciprocal-product derivative for two smooth nonvanishing
factors with algebraic lower bounds of orders k₁,k₂∈{0,1}. -/
theorem critical_inverse_product_pointwise
    (s t : ℝ→ℝ) (x s' t' c₁ c₂ B₁ B₂ : ℝ)
    (k₁ k₂ : ℕ) (hk₁ : k₁≤1) (hk₂ : k₂≤1)
    (hks : 1≤k₁+k₂) (hx0 : 0<x) (hx1 : x≤1)
    (hc₁ : 0<c₁) (hc₂ : 0<c₂) (hB₁ : 0≤B₁) (hB₂ : 0≤B₂)
    (hs : HasDerivAt s s' x) (ht : HasDerivAt t t' x)
    (hlo₁ : c₁*x^k₁≤|s x|) (hlo₂ : c₂*x^k₂≤|t x|)
    (hd₁ : |s'|≤B₁) (hd₂ : |t'|≤B₂) :
    let q := fun y=>(s y)⁻¹*(t y)⁻¹
    let q' := (-s'/(s x)^2)*(t x)⁻¹+(s x)⁻¹*(-t'/(t x)^2)
    let D := 1/(c₁*c₂)+B₁/(c₁^2*c₂)+B₂/(c₁*c₂^2)
    HasDerivAt q q' x ∧ q x≠0 ∧
      |q x|≤D/x^(k₁+k₂) ∧ |q'|≤D/x^(k₁+k₂+1) := by
  dsimp only
  have hsnz : s x≠0 := abs_pos.mp ((by positivity : 0<c₁*x^k₁).trans_le hlo₁)
  have htnz : t x≠0 := abs_pos.mp ((by positivity : 0<c₂*x^k₂).trans_le hlo₂)
  have hinvs : |(s x)⁻¹|≤1/(c₁*x^k₁) := by
    rw [abs_inv,←one_div]
    exact one_div_le_one_div_of_le (by positivity) hlo₁
  have hinvt : |(t x)⁻¹|≤1/(c₂*x^k₂) := by
    rw [abs_inv,←one_div]
    exact one_div_le_one_div_of_le (by positivity) hlo₂
  have hderivs : |-s'/(s x)^2|≤B₁/(c₁*x^k₁)^2 := by
    rw [abs_div,abs_neg,abs_of_nonneg (sq_nonneg (s x))]
    exact div_le_div_of_nonneg_left hB₁ (by positivity) (by
      rw [←sq_abs (s x)]
      exact pow_le_pow_left₀ (by positivity) hlo₁ 2) |>.trans' (div_le_div_of_nonneg_right hd₁ (by positivity))
  have hderivt : |-t'/(t x)^2|≤B₂/(c₂*x^k₂)^2 := by
    rw [abs_div,abs_neg,abs_of_nonneg (sq_nonneg (t x))]
    exact div_le_div_of_nonneg_left hB₂ (by positivity) (by
      rw [←sq_abs (t x)]
      exact pow_le_pow_left₀ (by positivity) hlo₂ 2) |>.trans' (div_le_div_of_nonneg_right hd₂ (by positivity))
  refine ⟨(hs.fun_inv hsnz).fun_mul (ht.fun_inv htnz),mul_ne_zero (inv_ne_zero hsnz) (inv_ne_zero htnz),?_,?_⟩
  · rw [abs_mul]
    calc
      _ ≤ (1/(c₁*x^k₁))*(1/(c₂*x^k₂)) :=
        mul_le_mul hinvs hinvt (abs_nonneg _) (by positivity)
      _ = (1/(c₁*c₂))/x^(k₁+k₂) := by rw [pow_add];field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith [show 0≤B₁/(c₁^2*c₂) by positivity,show 0≤B₂/(c₁*c₂^2) by positivity,show 0≤1/(c₁*c₂) by positivity]) (by positivity)
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have h1 := mul_le_mul hderivs hinvt (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul hinvs hderivt (abs_nonneg _) (by positivity)
    refine (add_le_add h1 h2).trans ?_
    have hk1 : k₁=0 ∨ k₁=1 := by omega
    have hk2 : k₂=0 ∨ k₂=1 := by omega
    rcases hk1 with rfl|rfl <;> rcases hk2 with rfl|rfl
    · omega
    · simp only [pow_zero,pow_one,mul_one,zero_add, Nat.reduceAdd]
      have hx2 : x^2≤x := by nlinarith
      have hE' : B₁/(c₁^2)*(1/(c₂*x))≤B₁/(c₁^2)*(1/(c₂*x^2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      refine (add_le_add hE' le_rfl).trans ?_
      calc
        _ = (B₁/(c₁^2*c₂)+B₂/(c₁*c₂^2))/x^2 := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith [show 0≤B₁/(c₁^2*c₂) by positivity,show 0≤B₂/(c₁*c₂^2) by positivity,show 0≤1/(c₁*c₂) by positivity]) (by positivity)
    · simp only [pow_zero,pow_one,mul_one, Nat.reduceAdd]
      have hx2 : x^2≤x := by nlinarith
      have hE : 1/(c₁*x)*(B₂/c₂^2)≤1/(c₁*x^2)*(B₂/c₂^2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      refine (add_le_add le_rfl hE).trans ?_
      calc
        _ = (B₁/(c₁^2*c₂)+B₂/(c₁*c₂^2))/x^2 := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith [show 0≤B₁/(c₁^2*c₂) by positivity,show 0≤B₂/(c₁*c₂^2) by positivity,show 0≤1/(c₁*c₂) by positivity]) (by positivity)
    · simp only [pow_one,Nat.reduceAdd]
      calc
        _ = (B₁/(c₁^2*c₂)+B₂/(c₁*c₂^2))/x^3 := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith [show 0≤B₁/(c₁^2*c₂) by positivity,show 0≤B₂/(c₁*c₂^2) by positivity,show 0≤1/(c₁*c₂) by positivity]) (by positivity)

def criticalSinFactor (m r x : ℝ) := Real.sin (Real.pi*m*(r+x))
def criticalSinDerivative (m r x : ℝ) := Real.pi*m*Real.cos (Real.pi*m*(r+x))

theorem criticalSinFactor_hasDerivAt (m r x : ℝ) :
    HasDerivAt (criticalSinFactor m r) (criticalSinDerivative m r x) x := by
  unfold criticalSinFactor criticalSinDerivative
  simpa [mul_comm] using (((hasDerivAt_id x).const_add r).const_mul (Real.pi*m)).sin

/-- Actual amplitude for product-to-sum of the two Abel leading tails.
Each k indicates whether its sine denominator vanishes at the chosen root.
The sine lower bounds are explicit local geometry hypotheses. -/
theorem critical_actual_sine_amplitude_oscillation
    (h : ℝ→ℝ) (a b C c₁ c₂ m l r ω θ : ℝ) (L : ℝ≥0) (k₁ k₂ : ℕ)
    (hk₁ : k₁≤1) (hk₂ : k₂≤1) (hks : 1≤k₁+k₂)
    (ha : 0<a) (hab : a≤b) (hb : b≤1) (hω : 1/a ≤ |ω|)
    (hC : 0≤C) (hc₁ : 0<c₁) (hc₂ : 0<c₂)
    (hl : LipschitzWith L h)
    (hh : ∀ x∈Icc a b, |h x|≤C*x^(k₁+k₂-1))
    (hlo₁ : ∀ x∈Icc a b, c₁*x^k₁≤|criticalSinFactor m r x|)
    (hlo₂ : ∀ x∈Icc a b, c₂*x^k₂≤|criticalSinFactor l r x|) :
    |∫ x in a..b,h x*((criticalSinFactor m r x)⁻¹*(criticalSinFactor l r x)⁻¹)*Real.cos (ω*x+θ)|
      ≤2*((C+(L:ℝ))*(1/(c₁*c₂)+|Real.pi*m|/(c₁^2*c₂)+|Real.pi*l|/(c₁*c₂^2))) := by
  let s := criticalSinFactor m r
  let t := criticalSinFactor l r
  let q := fun x=>(s x)⁻¹*(t x)⁻¹
  let dq := fun x=>(-criticalSinDerivative m r x/(s x)^2)*(t x)⁻¹+(s x)⁻¹*(-criticalSinDerivative l r x/(t x)^2)
  let D := 1/(c₁*c₂)+|Real.pi*m|/(c₁^2*c₂)+|Real.pi*l|/(c₁*c₂^2)
  have hclaims (x : ℝ) (hx : x∈Icc a b) :
      HasDerivAt q (dq x) x ∧ q x≠0 ∧ |q x|≤D/x^(k₁+k₂) ∧ |dq x|≤D/x^(k₁+k₂+1) := by
    have hx0 : 0<x := ha.trans_le hx.1
    have hx1 : x≤1 := hx.2.trans hb
    have hd₁ : |criticalSinDerivative m r x|≤|Real.pi*m| := by
      rw [criticalSinDerivative,abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hd₂ : |criticalSinDerivative l r x|≤|Real.pi*l| := by
      rw [criticalSinDerivative,abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    exact critical_inverse_product_pointwise s t x _ _ c₁ c₂ _ _ k₁ k₂ hk₁ hk₂ hks hx0 hx1 hc₁ hc₂
      (abs_nonneg _) (abs_nonneg _) (criticalSinFactor_hasDerivAt m r x) (criticalSinFactor_hasDerivAt l r x)
      (hlo₁ x hx) (hlo₂ x hx) hd₁ hd₂
  have hsNZ (x : ℝ) (hx : x∈Icc a b) : s x≠0 :=
    abs_pos.mp ((by have := ha.trans_le hx.1; positivity : 0<c₁*x^k₁).trans_le (hlo₁ x hx))
  have htNZ (x : ℝ) (hx : x∈Icc a b) : t x≠0 :=
    abs_pos.mp ((by have := ha.trans_le hx.1; positivity : 0<c₂*x^k₂).trans_le (hlo₂ x hx))
  have hsSmooth : ContDiff ℝ 1 s := by unfold s criticalSinFactor;fun_prop
  have htSmooth : ContDiff ℝ 1 t := by unfold t criticalSinFactor;fun_prop
  have hqSmooth : ContDiffOn ℝ 1 q (Icc a b) := by
    unfold q
    exact (hsSmooth.contDiffOn.inv hsNZ).mul (htSmooth.contDiffOn.inv htNZ)
  have hdegree : k₁+k₂-1≤1 := by omega
  have hpow : k₁+k₂-1+1=k₁+k₂ := by omega
  have hpow' : k₁+k₂-1+2=k₁+k₂+1 := by omega
  have hqb (x : ℝ) (hx : x∈Icc a b) : |q x|≤D/x^(k₁+k₂-1+1) := by
    rw [hpow]
    exact (hclaims x hx).2.2.1
  have hdqb (x : ℝ) (hx : x∈Icc a b) : |dq x|≤D/x^(k₁+k₂-1+2) := by
    rw [hpow']
    exact (hclaims x hx).2.2.2
  exact critical_amplitude_oscillation h q dq a b C D ω θ L (k₁+k₂-1) hdegree ha hab hb hω hC
    (by unfold D; positivity) hl hqSmooth (fun x hx=>(hclaims x hx).1) (fun x hx=>(hclaims x hx).2.1) hh hqb hdqb

#print axioms critical_inverse_product_pointwise
#print axioms critical_actual_sine_amplitude_oscillation
end CriticalOriginalConstant
