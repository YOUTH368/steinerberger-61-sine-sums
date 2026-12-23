/- SPDX-License-Identifier: MIT -/
import CenteredSecondJoined

set_option warningAsError true
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace

namespace SineSquareTail

private theorem testMul_memLp (ψ : ℝ → ℝ) (hψ : Measurable ψ) (G : ℝ) (_hG : 0 ≤ G) (hb : ∀ x, |ψ x| ≤ G) (f : UnitL2) :
    MemLp (fun x => ψ x * f x) 2 unitMeasure := by
  apply (Lp.memLp f).of_le_mul (c := G)
    (hψ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  apply Eventually.of_forall
  intro x
  have hw : ‖ψ x‖ ≤ G := by simpa [Real.norm_eq_abs] using hb x
  change ‖ψ x * f x‖ ≤ G * ‖f x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)

def testMul (ψ : ℝ → ℝ) (hψ : Measurable ψ) (G : ℝ) (hG : 0 ≤ G) (hb : ∀ x, |ψ x| ≤ G) (f : UnitL2) : UnitL2 :=
  (testMul_memLp ψ hψ G hG hb f).toLp _

theorem testMul_ae (ψ : ℝ → ℝ) (hψ : Measurable ψ) (G : ℝ) (hG : 0 ≤ G) (hb : ∀ x, |ψ x| ≤ G) (f : UnitL2) :
    (testMul ψ hψ G hG hb f : ℝ → ℝ) =ᵐ[unitMeasure] fun x => ψ x * f x :=
  (testMul_memLp ψ hψ G hG hb f).coeFn_toLp

def testMulLinear (ψ : ℝ → ℝ) (hψ : Measurable ψ) (G : ℝ) (hG : 0 ≤ G) (hb : ∀ x, |ψ x| ≤ G) : UnitL2 →ₗ[ℝ] UnitL2 where
  toFun := testMul ψ hψ G hG hb
  map_add' f g := by
    apply Lp.ext
    filter_upwards [testMul_ae ψ hψ G hG hb (f+g), testMul_ae ψ hψ G hG hb f, testMul_ae ψ hψ G hG hb g,
      Lp.coeFn_add f g, Lp.coeFn_add (testMul ψ hψ G hG hb f) (testMul ψ hψ G hG hb g)] with x hfg hf hg hadd hout
    rw [hfg, hout]
    simp only [Pi.add_apply] at hadd ⊢
    rw [hadd,hf,hg]
    ring
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [testMul_ae ψ hψ G hG hb (c • f), testMul_ae ψ hψ G hG hb f,
      Lp.coeFn_smul c f, Lp.coeFn_smul c (testMul ψ hψ G hG hb f)] with x hcf hf hsmul hout
    rw [hcf]
    change ψ x * (c • f) x = (c • testMul ψ hψ G hG hb f) x
    rw [hout,hsmul]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hf]
    ring

def testMulCLM (ψ : ℝ → ℝ) (hψ : Measurable ψ) (G : ℝ) (hG : 0 ≤ G) (hb : ∀ x, |ψ x| ≤ G) : UnitL2 →L[ℝ] UnitL2 :=
  (testMulLinear ψ hψ G hG hb).mkContinuous G (by
    intro f
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    change ∀ᵐ x ∂unitMeasure, ‖testMul ψ hψ G hG hb f x‖ ≤ G * ‖f x‖
    filter_upwards [testMul_ae ψ hψ G hG hb f] with x hx
    rw [hx,norm_mul]
    exact mul_le_mul_of_nonneg_right
      (by simpa [Real.norm_eq_abs] using hb x) (norm_nonneg _))

theorem inner_testMulCLM (ψ : ℝ → ℝ) (hψ : Measurable ψ) (G : ℝ) (hG : 0 ≤ G) (hb : ∀ x, |ψ x| ≤ G) (f g : UnitL2) :
    ⟪f, testMulCLM ψ hψ G hG hb g⟫_ℝ = ∫ x, f x * g x * ψ x ∂unitMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [testMul_ae ψ hψ G hG hb g] with x hx
  change (testMul ψ hψ G hG hb g x)*f x = _
  rw [hx]
  ring


#print axioms inner_testMulCLM
end SineSquareTail
