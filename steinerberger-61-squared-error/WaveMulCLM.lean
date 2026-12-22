/- SPDX-License-Identifier: MIT -/
import CosineTailMixed

set_option warningAsError true
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace

namespace SineSquareTail

private theorem waveMul_memLp (h : ℤ) (f : UnitL2) :
    MemLp (fun x => wave h x * f x) 2 unitMeasure := by
  apply (Lp.memLp f).of_le_mul (c := 1)
    ((wave_continuous h).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  apply Eventually.of_forall
  intro x
  have hw : ‖wave h x‖ ≤ 1 := by simpa [wave, Real.norm_eq_abs] using Real.abs_cos_le_one _
  change ‖wave h x * f x‖ ≤ 1 * ‖f x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)

def waveMul (h : ℤ) (f : UnitL2) : UnitL2 :=
  (waveMul_memLp h f).toLp _

theorem waveMul_ae (h : ℤ) (f : UnitL2) :
    (waveMul h f : ℝ → ℝ) =ᵐ[unitMeasure] fun x => wave h x * f x :=
  (waveMul_memLp h f).coeFn_toLp

def waveMulLinear (h : ℤ) : UnitL2 →ₗ[ℝ] UnitL2 where
  toFun := waveMul h
  map_add' f g := by
    apply Lp.ext
    filter_upwards [waveMul_ae h (f+g), waveMul_ae h f, waveMul_ae h g,
      Lp.coeFn_add f g, Lp.coeFn_add (waveMul h f) (waveMul h g)] with x hfg hf hg hadd hout
    rw [hfg, hout]
    simp only [Pi.add_apply] at hadd ⊢
    rw [hadd,hf,hg]
    ring
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [waveMul_ae h (c • f), waveMul_ae h f,
      Lp.coeFn_smul c f, Lp.coeFn_smul c (waveMul h f)] with x hcf hf hsmul hout
    rw [hcf]
    change wave h x * (c • f) x = (c • waveMul h f) x
    rw [hout,hsmul]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hf]
    ring

def waveMulCLM (h : ℤ) : UnitL2 →L[ℝ] UnitL2 :=
  (waveMulLinear h).mkContinuous 1 (by
    intro f
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    change ∀ᵐ x ∂unitMeasure, ‖waveMul h f x‖ ≤ 1 * ‖f x‖
    filter_upwards [waveMul_ae h f] with x hx
    rw [hx,norm_mul]
    exact mul_le_mul_of_nonneg_right
      (by simpa [wave, Real.norm_eq_abs] using Real.abs_cos_le_one _) (norm_nonneg _))

theorem inner_waveMulCLM (h : ℤ) (f g : UnitL2) :
    ⟪f, waveMulCLM h g⟫_ℝ = ∫ x, f x * g x * wave h x ∂unitMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [waveMul_ae h g] with x hx
  change (waveMul h g x)*f x = _
  rw [hx]
  ring

/-- The actual shifted infinite correlation is the iterated sum of tested
term correlations, using continuity of multiplication by the bounded wave. -/
theorem integral_cosineTail_mul_wave {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (n : ℕ) (h : ℤ) :
    (∫ x, cosineTail a n x * cosineTail b n x * wave h x ∂unitMeasure) =
      ∑' k, ∑' j, ∫ x, cosineTerm a n k x * cosineTerm b n j x * wave h x ∂unitMeasure := by
  simp_rw [← inner_waveMulCLM]
  have hsA : HasSum (cosineTerm a n) (cosineTail a n) :=
    (summable_shifted_dilated ha n).hasSum
  have hsB : HasSum (cosineTerm b n) (cosineTail b n) :=
    (summable_shifted_dilated hb n).hasSum
  have hrow (k : ℕ) :
      HasSum (fun j => ⟪cosineTerm a n k, waveMulCLM h (cosineTerm b n j)⟫_ℝ)
        ⟪cosineTerm a n k, waveMulCLM h (cosineTail b n)⟫_ℝ := by
    exact ((innerSL ℝ (cosineTerm a n k)).comp (waveMulCLM h)).hasSum hsB
  simp_rw [(hrow _).tsum_eq]
  exact ((innerSLFlip ℝ (waveMulCLM h (cosineTail b n))).hasSum hsA).tsum_eq.symm

#print axioms inner_waveMulCLM
#print axioms integral_cosineTail_mul_wave
end SineSquareTail
