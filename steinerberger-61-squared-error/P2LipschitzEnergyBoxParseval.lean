/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
set_option warningAsError true
noncomputable section
open Filter MeasureTheory AddCircle
open scoped Topology ENNReal
namespace SineSquareTail

abbrev LipUnitCircle := AddCircle (1:ℝ)
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩

def lipCircleShift (f : C(LipUnitCircle,ℂ)) (t : ℝ) : C(LipUnitCircle,ℂ) :=
  ⟨fun x => f (x+(t:LipUnitCircle)), f.continuous.comp (by fun_prop)⟩

def lipCircleShiftDiff (f : C(LipUnitCircle,ℂ)) (t : ℝ) : C(LipUnitCircle,ℂ) :=
  ⟨fun x => f (x+(t:LipUnitCircle))-f x,(lipCircleShift f t).continuous.sub f.continuous⟩

theorem lipCircle_fourier_add_arg (h : ℤ) (x y : LipUnitCircle) :
    fourier h (x+y)=fourier h x*fourier h y := by
  simp only [fourier_apply,zsmul_add,toCircle_add,Circle.coe_mul]

theorem lipCircleShift_coeff (f : C(LipUnitCircle,ℂ)) (t : ℝ) (h : ℤ) :
    fourierCoeff (lipCircleShift f t) h=fourier h (t:LipUnitCircle)*fourierCoeff f h := by
  have hunit : fourier h (t:LipUnitCircle)*fourier (-h) (t:LipUnitCircle)=1 := by
    rw [← fourier_add,add_neg_cancel,fourier_zero]
  unfold fourierCoeff
  simp only [smul_eq_mul,lipCircleShift,ContinuousMap.coe_mk]
  have he : (fun x : LipUnitCircle => fourier (-h) x*f (x+(t:LipUnitCircle)))=
    fun x => fourier h (t:LipUnitCircle)*(fourier (-h) (x+(t:LipUnitCircle))*f (x+(t:LipUnitCircle))) := by
    funext x
    rw [lipCircle_fourier_add_arg]
    calc
      _ = (fourier h (t:LipUnitCircle)*fourier (-h) (t:LipUnitCircle))*
        (fourier (-h) x*f (x+(t:LipUnitCircle))) := by rw [hunit,one_mul]
      _ = _ := by ring
  rw [he,integral_const_mul,integral_add_right_eq_self (fun x : LipUnitCircle => fourier (-h) x*f x) (t:LipUnitCircle)]

private theorem lipCircle_cont_integrable (f : C(LipUnitCircle,ℂ)) :
    Integrable f haarAddCircle :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem lipCircleShiftDiff_coeff (f : C(LipUnitCircle,ℂ)) (t : ℝ) (h : ℤ) :
    fourierCoeff (lipCircleShiftDiff f t) h=(fourier h (t:LipUnitCircle)-1)*fourierCoeff f h := by
  have h1 := (lipCircle_cont_integrable (lipCircleShift f t)).fourier_smul (-h)
  have h2 := (lipCircle_cont_integrable f).fourier_smul (-h)
  unfold fourierCoeff
  change (∫ x : LipUnitCircle, fourier (-h) x*(f (x+(t:LipUnitCircle))-f x) ∂haarAddCircle)=
    (fourier h (t:LipUnitCircle)-1)*(∫ x : LipUnitCircle,fourier (-h) x*f x ∂haarAddCircle)
  simp_rw [mul_sub]
  rw [integral_sub (by simpa only [lipCircleShift,ContinuousMap.coe_mk,smul_eq_mul] using h1)
    (by simpa only [smul_eq_mul] using h2)]
  change fourierCoeff (lipCircleShift f t) h-fourierCoeff f h=_
  rw [lipCircleShift_coeff]
  unfold fourierCoeff
  simp only [smul_eq_mul]
  ring

/-- Parseval upper bound for continuous circle functions with a pointwise
uniform norm bound. -/
theorem lipCircle_coeff_sq_sum_le (g : C(LipUnitCircle,ℂ)) (C : ℝ)
    (_hC : 0≤C) (hg : ∀ x, ‖g x‖≤C) (S : Finset ℤ) :
    (∑ h∈S,‖fourierCoeff g h‖^2)≤C^2 := by
  have hL : MemLp g 2 haarAddCircle :=
    MemLp.of_bound g.continuous.aestronglyMeasurable C (Eventually.of_forall hg)
  have h := hasSum_sq_fourierCoeff (hL.toLp g)
  have hcoeff := fourierCoeff_congr_ae (hL.coeFn_toLp)
  rw [hcoeff] at h
  have hnorm : (∫ x : LipUnitCircle,‖hL.toLp g x‖^2 ∂haarAddCircle)=∫ x,‖g x‖^2 ∂haarAddCircle := by
    apply integral_congr_ae
    filter_upwards [hL.coeFn_toLp] with x hx
    rw [hx]
  rw [hnorm] at h
  have hi : Integrable (fun x : LipUnitCircle => ‖g x‖^2) haarAddCircle :=
    (g.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hbound : (∫ x : LipUnitCircle,‖g x‖^2 ∂haarAddCircle)≤C^2 := by
    calc
      _ ≤ ∫ _x : LipUnitCircle,C^2 ∂haarAddCircle := integral_mono hi (integrable_const _) (fun x =>
        pow_le_pow_left₀ (norm_nonneg _) (hg x) 2)
      _ = _ := by simp
  exact (h.summable.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans (h.tsum_eq.le.trans hbound)

/-- Elementary chord estimate on the half-circle. -/
theorem lipCircle_fourier_chord_lower (h : ℤ) (t : ℝ) (ht : 0≤t)
    (hsmall : (h.natAbs:ℝ)*t≤1/2) :
    4*(h.natAbs:ℝ)*t≤‖fourier h (t:LipUnitCircle)-1‖ := by
  have habs : |(h:ℝ)|=(h.natAbs:ℝ) := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  have hh : |Real.pi*(h:ℝ)*t|≤Real.pi/2 := by
    rw [abs_mul,abs_mul,abs_of_pos Real.pi_pos,abs_of_nonneg ht,habs]
    calc
      _ = Real.pi*((h.natAbs:ℝ)*t) := by ring
      _ ≤ Real.pi*(1/2) := mul_le_mul_of_nonneg_left hsmall Real.pi_pos.le
      _ = _ := by ring
  have hs := Real.mul_abs_le_abs_sin hh
  rw [fourier_coe_apply]
  change 4*(h.natAbs:ℝ)*t≤‖Complex.exp (2*(Real.pi:ℂ)*Complex.I*(h:ℂ)*(t:ℂ)/(1:ℂ))-1‖
  rw [div_one,show 2*(Real.pi:ℂ)*Complex.I*(h:ℂ)*(t:ℂ)=
    Complex.I*((2*Real.pi*(h:ℝ)*t:ℝ):ℂ) by push_cast;ring,
    Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    show 2*Real.pi*(h:ℝ)*t/2=Real.pi*(h:ℝ)*t by ring,
    abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
  rw [abs_mul,abs_mul,abs_of_pos Real.pi_pos,abs_of_nonneg ht,habs] at hs
  calc
    _ = 2*((2/Real.pi)*(Real.pi*(h.natAbs:ℝ)*t)) := by field_simp [Real.pi_ne_zero];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by norm_num)

/-- H1 Fourier-energy bound for Lipschitz periodic tests, using finite
translations and Parseval without invoking almost-everywhere derivatives. -/
theorem lipCircle_fourier_energy (f : C(LipUnitCircle,ℂ)) (L : ℝ) (hL : 0≤L)
    (hlip : ∀ (x : LipUnitCircle) (t : ℝ), ‖f (x+(t:LipUnitCircle))-f x‖≤L*|t|) :
    Summable (fun h : ℤ => ((h.natAbs:ℝ)*‖fourierCoeff f h‖)^2) ∧
    (∑' h : ℤ, ((h.natAbs:ℝ)*‖fourierCoeff f h‖)^2) ≤ L^2/16 := by
  have hS (S : Finset ℤ) : (∑ h∈S,((h.natAbs:ℝ)*‖fourierCoeff f h‖)^2)≤L^2/16 := by
    let H : ℕ := 1+∑ h∈S,h.natAbs
    let t : ℝ := 1/(2*(H:ℝ))
    have hH : 0<H := by dsimp [H];omega
    have ht : 0<t := by dsimp [t];positivity
    let g := lipCircleShiftDiff f t
    have hg (x : LipUnitCircle) : ‖g x‖≤L*t := by
      exact (hlip x t).trans_eq (by rw [abs_of_pos ht])
    have hParseval := lipCircle_coeff_sq_sum_le g (L*t) (by positivity) hg S
    have hterm (h : ℤ) (hh : h∈S) :
        (4*t)^2*((h.natAbs:ℝ)*‖fourierCoeff f h‖)^2≤‖fourierCoeff g h‖^2 := by
      have hnat : h.natAbs≤H := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hh).trans (by dsimp [H];omega)
      have hHt : (H:ℝ)*t=1/2 := by dsimp [t];field_simp
      have hsmall : (h.natAbs:ℝ)*t≤1/2 :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hnat) ht.le).trans_eq hHt
      have hch := lipCircle_fourier_chord_lower h t ht.le hsmall
      have hnorm : (4*t)*((h.natAbs:ℝ)*‖fourierCoeff f h‖)≤‖fourierCoeff g h‖ := by
        rw [show g=lipCircleShiftDiff f t from rfl,lipCircleShiftDiff_coeff,norm_mul]
        calc
          _ = (4*(h.natAbs:ℝ)*t)*‖fourierCoeff f h‖ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hch (norm_nonneg _)
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hnorm 2
    apply (mul_le_mul_iff_right₀ (show 0<(4*t)^2 by positivity)).mp
    calc
      _ = ∑ h∈S,(4*t)^2*((h.natAbs:ℝ)*‖fourierCoeff f h‖)^2 := by rw [Finset.mul_sum]
      _ ≤ ∑ h∈S,‖fourierCoeff g h‖^2 := Finset.sum_le_sum hterm
      _ ≤ (L*t)^2 := hParseval
      _ = _ := by ring
  have hs := summable_of_sum_le (f:=fun h : ℤ => ((h.natAbs:ℝ)*‖fourierCoeff f h‖)^2)
    (fun _ => sq_nonneg _) hS
  exact ⟨hs,hs.tsum_le_of_sum_le hS⟩

#print axioms lipCircleShift_coeff
#print axioms lipCircle_fourier_chord_lower
#print axioms lipCircle_fourier_energy
end SineSquareTail

set_option warningAsError true
noncomputable section
open Filter MeasureTheory AddCircle Set
open scoped Topology ENNReal
namespace SineSquareTail
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩

/-- Fourier multiplier of a one-sided averaging interval, on the unit circle. -/
def lipBoxMultiplier (δ : ℝ) (h : ℤ) : ℂ :=
  (δ:ℂ)⁻¹*(∫ t in (0:ℝ)..δ, fourier h (t:AddCircle (1:ℝ)))

def lipBoxKernel (δ : ℝ) : ℝ→ℂ :=
  (Icc (0:ℝ) δ).indicator (fun _ => (δ:ℂ)⁻¹)

theorem lipBoxKernel_coeff (δ : ℝ) (hδ : 0<δ) (hδ1 : δ≤1) (h : ℤ) :
    fourierCoeffOn (by norm_num : (0:ℝ)<1) (lipBoxKernel δ) (-h)=lipBoxMultiplier δ h := by
  rw [fourierCoeffOn_eq_integral,sub_zero,one_div_one,one_smul,neg_neg,lipBoxMultiplier]
  simp only [smul_eq_mul]
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
  have he : (fun t : ℝ => fourier h (t:AddCircle (1:ℝ))*lipBoxKernel δ t)=
      (Icc (0:ℝ) δ).indicator (fun t => (δ:ℂ)⁻¹*fourier h (t:AddCircle (1:ℝ))) := by
    funext t
    by_cases ht : t∈Icc (0:ℝ) δ
    · simp only [lipBoxKernel,indicator_of_mem ht,mul_comm]
    · simp only [lipBoxKernel,indicator_of_notMem ht,mul_zero]
  rw [he,integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
    inter_eq_self_of_subset_left (show Icc (0:ℝ) δ⊆Icc 0 1 from fun _ ht => ⟨ht.1,ht.2.trans hδ1⟩),
    integral_const_mul,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hδ.le]

theorem lipBoxKernel_memLp (δ : ℝ) (hδ : 0<δ) :
    MemLp (lipBoxKernel δ) 2 (volume.restrict (Ioc (0:ℝ) 1)) := by
  have hm : Measurable (lipBoxKernel δ) := measurable_const.indicator measurableSet_Icc
  apply MemLp.of_bound hm.aestronglyMeasurable (δ⁻¹)
  apply Eventually.of_forall
  intro t
  by_cases ht : t∈Icc (0:ℝ) δ
  · simp only [lipBoxKernel,indicator_of_mem ht,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
    rfl
  · rw [lipBoxKernel,indicator_of_notMem ht,norm_zero]
    positivity

theorem lipBoxKernel_norm_sq_integral (δ : ℝ) (hδ : 0<δ) (hδ1 : δ≤1) :
    (∫ t in (0:ℝ)..1, ‖lipBoxKernel δ t‖^2)=1/δ := by
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
  have he : (fun t : ℝ => ‖lipBoxKernel δ t‖^2)=
      (Icc (0:ℝ) δ).indicator (fun _ => (δ⁻¹)^2) := by
    funext t
    by_cases ht : t∈Icc (0:ℝ) δ
    · simp only [lipBoxKernel,indicator_of_mem ht,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
    · simp only [lipBoxKernel,indicator_of_notMem ht,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0)]
  rw [he,integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
    inter_eq_self_of_subset_left (show Icc (0:ℝ) δ⊆Icc 0 1 from fun _ ht => ⟨ht.1,ht.2.trans hδ1⟩),
    integral_const,Measure.real,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,
    ENNReal.toReal_ofReal hδ.le,smul_eq_mul]
  field_simp

/-- The exact squared Fourier-multiplier sum of the box average. This is
Parseval for the normalized step kernel, without asymptotic bounds. -/
theorem lipBoxMultiplier_parseval (δ : ℝ) (hδ : 0<δ) (hδ1 : δ≤1) :
    HasSum (fun h : ℤ => ‖lipBoxMultiplier δ h‖^2) (1/δ) := by
  have hs := hasSum_sq_fourierCoeffOn (by norm_num : (0:ℝ)<1) (lipBoxKernel_memLp δ hδ)
  rw [sub_zero,inv_one,one_smul,lipBoxKernel_norm_sq_integral δ hδ hδ1] at hs
  have hneg := (Equiv.neg ℤ).hasSum_iff.mpr hs
  change HasSum (fun i : ℤ => ‖fourierCoeffOn (by norm_num : (0:ℝ)<1) (lipBoxKernel δ) (-i)‖^2) (1/δ) at hneg
  simpa only [lipBoxKernel_coeff δ hδ hδ1] using hneg

#print axioms lipBoxKernel_coeff
#print axioms lipBoxMultiplier_parseval
end SineSquareTail
