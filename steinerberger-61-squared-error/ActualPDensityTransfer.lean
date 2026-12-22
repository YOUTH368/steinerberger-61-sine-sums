/- SPDX-License-Identifier: MIT -/
import GeneralLpPrefixIntegrable
import GeneralPDensityComparison
set_option warningAsError true
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61AlmostEverywhere SineGeneralP

def scaledActualError (n : ℕ) (p : ℝ) (x : ℝ) : ℝ :=
  (n:ℝ)^(1/p)*(centeredSine n x-rateLimit x)

def scaledPrefixError (n M : ℕ) (p : ℝ) (x : ℝ) : ℝ :=
  (n:ℝ)^(1/p)*centeredErrorPrefix n M x

def actualLpUniformConst (p : ℝ) : ℝ :=
  (2/Real.pi)*(scalarTailMassConst p)^(1/p)

private theorem scalarTailMassConst_nonneg (p : ℝ) (hp : 1 < p) :
    0 ≤ scalarTailMassConst p := by
  unfold scalarTailMassConst
  have h := Real.rpow_nonneg (show 0 ≤ logSinRateConst+2*p by linarith [logSinRateConst_nonneg]) p
  positivity

theorem scaled_actual_error_diff_memLp_bound (n M : ℕ) (hn : 2 ≤ n) (p : ℝ) (hp : 1 < p) :
    let f := scaledActualError n p-scaledPrefixError n M p
    MemLp f (ENNReal.ofReal p) unitLebesgue ∧
    lpNorm f (ENNReal.ofReal p) unitLebesgue ≤ actualLpUniformConst p/(2*(M:ℝ)+1) := by
  dsimp only
  let f := scaledActualError n p-scaledPrefixError n M p
  have he : f = (n:ℝ)^(1/p) •
      (fun x => centeredSine n x-rateLimit x-centeredErrorPrefix n M x) := by
    funext x
    simp only [f,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,scaledActualError,scaledPrefixError]
    ring
  have hf : Measurable f := by
    rw [he]
    unfold centeredSine rateLimit centeredErrorPrefix cosTailError cosHarmonic
    fun_prop
  have hnorm := centered_error_prefix_tail_scaled n M hn p hp
  have hC : 0 ≤ scalarTailMassConst p := scalarTailMassConst_nonneg p hp
  have hB : ENNReal.ofReal (2/(Real.pi*(2*(M:ℝ)+1))) *
      (ENNReal.ofReal (scalarTailMassConst p))^(1/p) =
      ENNReal.ofReal (actualLpUniformConst p/(2*(M:ℝ)+1)) := by
    unfold actualLpUniformConst
    rw [ENNReal.ofReal_rpow_of_nonneg hC (by positivity : 0 ≤ 1/p),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [Real.pi_ne_zero,show 2*(M:ℝ)+1≠0 by positivity]
  have hnorm' : eLpNorm f (ENNReal.ofReal p) unitLebesgue ≤
      ENNReal.ofReal (actualLpUniformConst p/(2*(M:ℝ)+1)) := by
    rw [he,eLpNorm_const_smul,Real.enorm_eq_ofReal_abs,abs_of_nonneg (by positivity : 0≤(n:ℝ)^(1/p)),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    exact hnorm.trans_eq hB
  have hm : MemLp f (ENNReal.ofReal p) unitLebesgue :=
    ⟨hf.aestronglyMeasurable,hnorm'.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hm,?_⟩
  rw [← toReal_eLpNorm hm.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm').trans_eq
    (ENNReal.toReal_ofReal (div_nonneg (by unfold actualLpUniformConst; exact mul_nonneg (by positivity) (Real.rpow_nonneg (scalarTailMassConst_nonneg p hp) _)) (by positivity)))

theorem scaled_actual_error_memLp_bound (n : ℕ) (hn : 2≤n) (p : ℝ) (hp : 1<p) :
    MemLp (scaledActualError n p) (ENNReal.ofReal p) unitLebesgue ∧
    lpNorm (scaledActualError n p) (ENNReal.ofReal p) unitLebesgue ≤ actualLpUniformConst p := by
  have h := scaled_actual_error_diff_memLp_bound n 0 hn p hp
  have he : scaledPrefixError n 0 p=0 := by funext x; simp [scaledPrefixError,centeredErrorPrefix]
  simpa [he] using h

theorem scaled_prefix_error_memLp_bound (n M : ℕ) (hn : 2≤n) (p : ℝ) (hp : 1<p) :
    MemLp (scaledPrefixError n M p) (ENNReal.ofReal p) unitLebesgue ∧
    lpNorm (scaledPrefixError n M p) (ENNReal.ofReal p) unitLebesgue ≤ 2*actualLpUniformConst p := by
  let f := scaledActualError n p
  let g := scaledPrefixError n M p
  let q := ENNReal.ofReal p
  have hq : 1≤q := by dsimp [q]; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have hf := scaled_actual_error_memLp_bound n hn p hp
  have hd := scaled_actual_error_diff_memLp_bound n M hn p hp
  have he : f-(f-g)=g := sub_sub_cancel _ _
  refine ⟨?_,?_⟩
  · change MemLp g q unitLebesgue
    rw [← he]
    exact hf.1.sub hd.1
  · have h := lpNorm_sub_le hf.1 (g:=f-g) hq
    rw [he] at h
    have hA : 0≤actualLpUniformConst p := by unfold actualLpUniformConst; exact mul_nonneg (by positivity) (Real.rpow_nonneg (scalarTailMassConst_nonneg p hp) _)
    have hd' := hd.2.trans (div_le_self hA (by linarith [Nat.cast_nonneg (α:=ℝ) M]))
    change lpNorm g q unitLebesgue ≤ 2*actualLpUniformConst p
    linarith [hf.2]

private theorem scaled_density_power_norm (p : ℝ) (hp : 1<p) {f : ℝ → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) unitLebesgue) :
    lpNorm f (ENNReal.ofReal p) unitLebesgue =
      (∫ x, |f x|^p ∂unitLebesgue)^(1/p) := by
  have hp0 : 0<p := by linarith
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable,ENNReal.toReal_ofReal hp0.le,one_div]
  simp only [Real.norm_eq_abs]

/-- Uniform weighted p-power error of the finite Fourier prefix after the
n^(1/p) scaling. The right side tends to zero as M→∞, uniformly in n≥2. -/
theorem actual_density_prefix_uniform (n M : ℕ) (hn : 2≤n) (p : ℝ) (hp : 1<p)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (G : ℝ) (hG : 0≤G) (hb : ∀x, |ψ x|≤G) :
    |(∫ x, ψ x*|scaledActualError n p x|^p ∂unitLebesgue)-
      (∫ x, ψ x*|scaledPrefixError n M p x|^p ∂unitLebesgue)| ≤
      G*p*(actualLpUniformConst p/(2*(M:ℝ)+1))*(3*actualLpUniformConst p)^(p-1) := by
  let f := scaledActualError n p
  let g := scaledPrefixError n M p
  let q := ENNReal.ofReal p
  let A := actualLpUniformConst p
  have hp0 : 0<p := by linarith
  have hq : 1≤q := by dsimp [q]; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have hA : 0≤A := by unfold A actualLpUniformConst; exact mul_nonneg (by positivity) (Real.rpow_nonneg (scalarTailMassConst_nonneg p hp) _)
  have hf := scaled_actual_error_memLp_bound n hn p hp
  have hg := scaled_prefix_error_memLp_bound n M hn p hp
  have hd := scaled_actual_error_diff_memLp_bound n M hn p hp
  let b (x : ℝ) := |f x|+|g x|
  have hbMem : MemLp b q unitLebesgue := by
    change MemLp ((fun x => |f x|)+(fun x => |g x|)) q unitLebesgue
    simpa [Real.norm_eq_abs] using hf.1.norm.add hg.1.norm
  have hb0 (x : ℝ) : 0≤b x := by dsimp [b]; positivity
  have hbn : lpNorm b q unitLebesgue ≤ 3*A := by
    have h := lpNorm_add_le hf.1.norm (g:=fun x => ‖g x‖) hq
    rw [lpNorm_norm hf.1.aestronglyMeasurable,lpNorm_norm hg.1.aestronglyMeasurable] at h
    change lpNorm b q unitLebesgue ≤ 3*A
    simp only [Real.norm_eq_abs] at h
    change lpNorm b q unitLebesgue ≤ lpNorm f q unitLebesgue+lpNorm g q unitLebesgue at h
    have hfn : lpNorm f q unitLebesgue ≤ A := hf.2
    have hgn : lpNorm g q unitLebesgue ≤ 2*A := hg.2
    linarith
  have hB : (∫ x, b x^p ∂unitLebesgue)^((p-1)/p) ≤ (3*A)^(p-1) := by
    have he := scaled_density_power_norm p hp hbMem
    simp_rw [abs_of_nonneg (hb0 _)] at he
    have hi : 0≤∫ x,b x^p ∂unitLebesgue := integral_nonneg fun x => Real.rpow_nonneg (hb0 x) _
    rw [show (p-1)/p=(1/p)*(p-1) by ring,Real.rpow_mul hi,← he]
    exact Real.rpow_le_rpow lpNorm_nonneg hbn (by linarith)
  have hD : (∫ x, |f x-g x|^p ∂unitLebesgue)^(1/p) ≤ A/(2*(M:ℝ)+1) := by
    have he := scaled_density_power_norm p hp hd.1
    simp only [Pi.sub_apply] at he
    exact he.symm ▸ hd.2
  have hcomp := power_density_comparison hp hf.1 hg.1
  change (∫ x, abs (|f x|^p-|g x|^p) ∂unitLebesgue) ≤ _ at hcomp
  have hcomp' : (∫ x, abs (|f x|^p-|g x|^p) ∂unitLebesgue) ≤
      p*(A/(2*(M:ℝ)+1))*(3*A)^(p-1) := by
    apply hcomp.trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left hD hp0.le) hB (by positivity) (by positivity)
  have hiF := hf.1.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hiG := hg.1.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  simp only [Real.norm_eq_abs,ENNReal.toReal_ofReal hp0.le] at hiF hiG
  have hfi : Integrable (fun x => ψ x*|f x|^p) unitLebesgue := by
    apply (hiF.const_mul G).mono'
    · exact (hψ.aestronglyMeasurable.mul hiF.1)
    · exact Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0≤|f x|^p)]
        exact mul_le_mul_of_nonneg_right (hb x) (by positivity)
  have hgi : Integrable (fun x => ψ x*|g x|^p) unitLebesgue := by
    apply (hiG.const_mul G).mono'
    · exact (hψ.aestronglyMeasurable.mul hiG.1)
    · exact Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0≤|g x|^p)]
        exact mul_le_mul_of_nonneg_right (hb x) (by positivity)
  have hi := (hiF.sub hiG).norm.const_mul G
  change |(∫ x, ψ x*|f x|^p ∂unitLebesgue)-(∫ x, ψ x*|g x|^p ∂unitLebesgue)| ≤ _
  rw [← integral_sub hfi hgi]
  calc
    _ ≤ ∫ x, |ψ x*|f x|^p-ψ x*|g x|^p| ∂unitLebesgue := abs_integral_le_integral_abs
    _ ≤ ∫ x, G*|(|f x|^p-|g x|^p)| ∂unitLebesgue := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
      · simpa only [Real.norm_eq_abs,Pi.sub_apply] using hi
      · exact Eventually.of_forall fun x => by
          change |ψ x*|f x|^p-ψ x*|g x|^p| ≤ G*|(|f x|^p-|g x|^p)|
          rw [← mul_sub,abs_mul]; exact mul_le_mul_of_nonneg_right (hb x) (abs_nonneg _)
    _ = G*(∫ x, |(|f x|^p-|g x|^p)| ∂unitLebesgue) := integral_const_mul _ _
    _ ≤ G*(p*(A/(2*(M:ℝ)+1))*(3*A)^(p-1)) := mul_le_mul_of_nonneg_left hcomp' hG
    _ = _ := by unfold A; ring

theorem actual_density_prefix_uniform_n (n M : ℕ) (hn : 2≤n) (p : ℝ) (hp : 1<p)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (G : ℝ) (hG : 0≤G) (hb : ∀x, |ψ x|≤G) :
    |(n:ℝ)*(∫ x, ψ x*|centeredSine n x-rateLimit x|^p ∂unitLebesgue)-
      (n:ℝ)*(∫ x, ψ x*|centeredErrorPrefix n M x|^p ∂unitLebesgue)| ≤
      (G*p*actualLpUniformConst p*(3*actualLpUniformConst p)^(p-1))/(2*(M:ℝ)+1) := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hp0 : 0<p := by linarith
  have hpow : ((n:ℝ)^(1/p))^p=(n:ℝ) := by
    rw [← Real.rpow_mul hnR.le,show 1/p*p=1 by field_simp,Real.rpow_one]
  have he (z : ℝ) : |(n:ℝ)^(1/p)*z|^p=(n:ℝ)*|z|^p := by
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hnR.le _),
      Real.mul_rpow (Real.rpow_nonneg hnR.le _) (abs_nonneg _),hpow]
  have h := actual_density_prefix_uniform n M hn p hp ψ hψ G hG hb
  simp only [scaledActualError,scaledPrefixError,he] at h
  have he' (z x : ℝ) : ψ x*((n:ℝ)*z)=(n:ℝ)*(ψ x*z) := by ring
  simp_rw [he',integral_const_mul] at h
  convert h using 1
  field_simp [show 2*(M:ℝ)+1≠0 by positivity]

#print axioms actual_density_prefix_uniform_n
#print axioms scaled_actual_error_diff_memLp_bound
#print axioms scaled_actual_error_memLp_bound
#print axioms scaled_prefix_error_memLp_bound
#print axioms actual_density_prefix_uniform
end SineSquareTail
