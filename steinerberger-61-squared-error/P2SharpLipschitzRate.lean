/- SPDX-License-Identifier: MIT -/
import ActualSquareQuantitative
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

/- SPDX-License-Identifier: MIT -/


set_option warningAsError true
noncomputable section
open Filter MeasureTheory AddCircle Set
open scoped Topology ENNReal
namespace SineSquareTail
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩

/-- One-sided periodic box average, as a bundled continuous circle function. -/
def lipBoxAverage (f : C(LipUnitCircle,ℂ)) (δ : ℝ) : C(LipUnitCircle,ℂ) where
  toFun x := (δ:ℂ)⁻¹*(∫ t in (0:ℝ)..δ,f (x+(t:LipUnitCircle)))
  continuous_toFun := by
    apply continuous_const.mul
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ:=volume) (f:=fun (x : LipUnitCircle) (t : ℝ) => f (x+(t:LipUnitCircle)))
    fun_prop

theorem lipBoxAverage_norm_le (f : C(LipUnitCircle,ℂ)) (δ : ℝ) (hδ : 0<δ) :
    ‖lipBoxAverage f δ‖≤‖f‖ := by
  rw [ContinuousMap.norm_eq_iSup_norm]
  apply ciSup_le
  intro x
  change ‖(δ:ℂ)⁻¹*(∫ t in (0:ℝ)..δ,f (x+(t:LipUnitCircle)))‖≤‖f‖
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun t : ℝ => f (x+(t:LipUnitCircle))) (a:=0) (b:=δ) (C:=‖f‖)
    (fun _ _ => f.norm_coe_le_norm _)
  rw [sub_zero,abs_of_pos hδ] at h
  calc
    _ ≤ δ⁻¹*(‖f‖*δ) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

theorem lipBoxAverage_uniform_error (f : C(LipUnitCircle,ℂ)) (δ L : ℝ)
    (hδ : 0<δ) (hL : 0≤L)
    (hlip : ∀ (x : LipUnitCircle) (t : ℝ), ‖f (x+(t:LipUnitCircle))-f x‖≤L*|t|) :
    ‖lipBoxAverage f δ-f‖≤L*δ := by
  rw [ContinuousMap.norm_eq_iSup_norm]
  apply ciSup_le
  intro x
  change ‖(δ:ℂ)⁻¹*(∫ t in (0:ℝ)..δ,f (x+(t:LipUnitCircle)))-f x‖≤_
  have he : (δ:ℂ)⁻¹*(∫ t in (0:ℝ)..δ,f (x+(t:LipUnitCircle)))-f x =
    (δ:ℂ)⁻¹*(∫ t in (0:ℝ)..δ,f (x+(t:LipUnitCircle))-f x) := by
    rw [intervalIntegral.integral_sub ((show Continuous (fun t : ℝ => f (x+(t:LipUnitCircle))) by fun_prop).intervalIntegrable _ _)
      intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,Complex.real_smul]
    field_simp [Complex.ofReal_ne_zero.mpr hδ.ne']
  rw [he,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun t : ℝ => f (x+(t:LipUnitCircle))-f x) (a:=0) (b:=δ) (C:=L*δ) (fun t ht => by
      have ht' : t∈Ioc (0:ℝ) δ := by simpa [Set.uIoc_of_le hδ.le] using ht
      exact (hlip x t).trans (by rw [abs_of_nonneg ht'.1.le]; exact mul_le_mul_of_nonneg_left ht'.2 hL))
  rw [sub_zero,abs_of_pos hδ] at h
  calc
    _ ≤ δ⁻¹*(L*δ*δ) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

/-- The shift curve is Lipschitz in the Banach space of continuous functions. -/
theorem lipCircleShift_lipschitz (f : C(LipUnitCircle,ℂ)) (L : ℝ) (hL : 0≤L)
    (hlip : ∀ (x : LipUnitCircle) (t : ℝ), ‖f (x+(t:LipUnitCircle))-f x‖≤L*|t|) :
    LipschitzWith ⟨L,hL⟩ (lipCircleShift f) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  change dist (lipCircleShift f s) (lipCircleShift f t)≤L*dist s t
  rw [dist_eq_norm,Real.dist_eq,ContinuousMap.norm_eq_iSup_norm]
  apply ciSup_le
  intro x
  change ‖f (x+(s:LipUnitCircle))-f (x+(t:LipUnitCircle))‖≤L*|s-t|
  have he : x+(s:LipUnitCircle)=(x+(t:LipUnitCircle))+((s-t:ℝ):LipUnitCircle) := by
    rw [QuotientAddGroup.mk_sub]
    abel
  rw [he]
  exact hlip _ _

private theorem lipBoxCoeff_int (f : C(LipUnitCircle,ℂ)) :
    Integrable f haarAddCircle :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def lipBoxCoeffLinear (h : ℤ) : C(LipUnitCircle,ℂ) →ₗ[ℂ] ℂ where
  toFun f := fourierCoeff f h
  map_add' f g := congrFun (fourierCoeff.add (lipBoxCoeff_int f) (lipBoxCoeff_int g)) h
  map_smul' c f := fourierCoeff.const_smul f c h

theorem lipBoxCoeffLinear_norm_le (h : ℤ) (f : C(LipUnitCircle,ℂ)) :
    ‖lipBoxCoeffLinear h f‖≤1*‖f‖ := by
  change ‖∫ x : LipUnitCircle,fourier (-h) x • f x ∂haarAddCircle‖≤_
  have hbd : ∀ x : LipUnitCircle,‖fourier (-h) x • f x‖≤‖f‖ := by
    intro x
    rw [norm_smul,fourier_apply,Circle.norm_coe,one_mul]
    exact f.norm_coe_le_norm _
  simpa using (norm_integral_le_of_norm_le_const (μ:=haarAddCircle) (C:=‖f‖) (Eventually.of_forall hbd))

def lipBoxCoeffCLM (h : ℤ) : C(LipUnitCircle,ℂ) →L[ℂ] ℂ :=
  (lipBoxCoeffLinear h).mkContinuous 1 (lipBoxCoeffLinear_norm_le h)

/-- The box average is exactly a Bochner average of translates in the
continuous-function Banach space. -/
theorem lipBoxAverage_Bochner (f : C(LipUnitCircle,ℂ)) (δ L : ℝ) (hL : 0≤L)
    (hlip : ∀ (x : LipUnitCircle) (t : ℝ), ‖f (x+(t:LipUnitCircle))-f x‖≤L*|t|) :
    lipBoxAverage f δ=(δ:ℂ)⁻¹ • ∫ t in (0:ℝ)..δ,lipCircleShift f t := by
  have hInt := (lipCircleShift_lipschitz f L hL hlip).continuous.intervalIntegrable (μ:=volume) 0 δ
  ext x
  change (δ:ℂ)⁻¹*(∫ t in (0:ℝ)..δ,f (x+(t:LipUnitCircle))) =
    (δ:ℂ)⁻¹*((∫ t in (0:ℝ)..δ,lipCircleShift f t) x)
  congr 1
  exact (ContinuousMap.evalCLM ℂ x).intervalIntegral_comp_comm hInt

/-- Fourier coefficient of the box average by continuous-linear-map
commutation with a Bochner integral, avoiding a product Fubini argument. -/
theorem lipBoxAverage_coeff_lipschitz (f : C(LipUnitCircle,ℂ)) (δ L : ℝ) (hL : 0≤L)
    (hlip : ∀ (x : LipUnitCircle) (t : ℝ), ‖f (x+(t:LipUnitCircle))-f x‖≤L*|t|) (h : ℤ) :
    fourierCoeff (lipBoxAverage f δ) h=lipBoxMultiplier δ h*fourierCoeff f h := by
  let C := lipBoxCoeffCLM h
  have hInt := (lipCircleShift_lipschitz f L hL hlip).continuous.intervalIntegrable (μ:=volume) 0 δ
  change C (lipBoxAverage f δ)=_
  rw [lipBoxAverage_Bochner f δ L hL hlip,map_smul,← C.intervalIntegral_comp_comm hInt]
  have he (t : ℝ) : C (lipCircleShift f t)=fourier h (t:LipUnitCircle)*fourierCoeff f h :=
    lipCircleShift_coeff f t h
  simp_rw [he]
  rw [intervalIntegral.integral_mul_const,lipBoxMultiplier,smul_eq_mul,mul_assoc]

#print axioms lipCircleShift_lipschitz
#print axioms lipBoxAverage_Bochner
#print axioms lipBoxAverage_coeff_lipschitz
end SineSquareTail

/- SPDX-License-Identifier: MIT -/

set_option warningAsError true
noncomputable section
open Filter MeasureTheory AddCircle Set
open scoped Topology ENNReal
namespace SineSquareTail
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩

theorem lipCircle_coeff_norm_le (f : C(LipUnitCircle,ℂ)) (h : ℤ) :
    ‖fourierCoeff f h‖≤‖f‖ := by
  unfold fourierCoeff
  have hb : ∀ x : LipUnitCircle, ‖fourier (-h) x • f x‖≤‖f‖ := by
    intro x
    rw [norm_smul,fourier_apply,Circle.norm_coe,one_mul]
    exact f.norm_coe_le_norm _
  simpa using (norm_integral_le_of_norm_le_const (μ:=haarAddCircle) (C:=‖f‖)
    (Eventually.of_forall hb))

theorem lipCircle_cauchy_tsum {ι : Type*} (a b : ι→ℝ)
    (ha : ∀ i, 0≤a i) (hb : ∀ i, 0≤b i)
    (hA : Summable (fun i => a i^2)) (hB : Summable (fun i => b i^2)) :
    Summable (fun i => a i*b i) ∧
    (∑' i,a i*b i)≤Real.sqrt ((∑' i,a i^2)*(∑' i,b i^2)) := by
  have hs := (hA.add hB).of_nonneg_of_le (fun i => mul_nonneg (ha i) (hb i)) (fun i => by
    have h := sq_nonneg (a i-b i)
    nlinarith)
  refine ⟨hs,hs.tsum_le_of_sum_le fun s => ?_⟩
  apply Real.le_sqrt_of_sq_le
  exact (Finset.sum_mul_sq_le_sq_mul_sq s a b).trans
    (mul_le_mul (hA.sum_le_tsum s (fun _ _ => sq_nonneg _))
      (hB.sum_le_tsum s (fun _ _ => sq_nonneg _)) (by positivity) (tsum_nonneg fun _ => sq_nonneg _))

/-- Exact summability and quantitative weighted Fourier norm after the
one-sided box average of a Lipschitz circle function. -/
theorem lipBoxAverage_weighted_coeff (f : C(LipUnitCircle,ℂ)) (δ L : ℝ)
    (hδ : 0<δ) (hδ1 : δ≤1) (hL : 0≤L)
    (hlip : ∀ (x : LipUnitCircle) (t : ℝ), ‖f (x+(t:LipUnitCircle))-f x‖≤L*|t|) :
    let g := lipBoxAverage f δ
    Summable (fun h : ℤ => ‖fourierCoeff g h‖*(16+12*|(h:ℝ)|)) ∧
      (∑' h : ℤ,‖fourierCoeff g h‖*(16+12*|(h:ℝ)|))≤16*‖f‖+7*L/Real.sqrt δ := by
  let g := lipBoxAverage f δ
  let a : ℤ→ℝ := fun h => (h.natAbs:ℝ)*‖fourierCoeff f h‖
  let b : ℤ→ℝ := fun h => ‖lipBoxMultiplier δ h‖
  have hA := lipCircle_fourier_energy f L hL hlip
  have hB := lipBoxMultiplier_parseval δ hδ hδ1
  have hp := lipCircle_cauchy_tsum a b (fun _ => by dsimp [a];positivity)
    (fun _ => norm_nonneg _) hA.1 hB.summable
  have hBsum : (∑' h : ℤ,b h^2)=1/δ := hB.tsum_eq
  have hAsum : (∑' h : ℤ,a h^2)≤L^2/16 := hA.2
  have hprod : (∑' h : ℤ,a h*b h)≤L/(4*Real.sqrt δ) := by
    refine hp.2.trans ?_
    rw [hBsum]
    calc
      _ ≤ Real.sqrt ((L^2/16)*(1/δ)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hAsum (by positivity))
      _ = _ := by
        rw [one_div,← div_eq_mul_inv]
        rw [Real.sqrt_div (by positivity),Real.sqrt_div (by positivity),
          Real.sqrt_sq_eq_abs,abs_of_nonneg hL]
        rw [show (16:ℝ)=4^2 by norm_num,Real.sqrt_sq (by norm_num : 0≤(4:ℝ))]
        ring
  have hgcoeff (h : ℤ) : (h.natAbs:ℝ)*‖fourierCoeff g h‖=a h*b h := by
    rw [show g=lipBoxAverage f δ from rfl,lipBoxAverage_coeff_lipschitz f δ L hL hlip h,norm_mul]
    dsimp [a,b]
    ring
  let D : ℤ→ℝ := fun h => if h=0 then 16*‖f‖ else 0
  have hD : Summable D := (hasSum_single 0 (fun h hh => if_neg hh) (f:=D)).summable
  have hmaj (h : ℤ) : ‖fourierCoeff g h‖*(16+12*|(h:ℝ)|)≤D h+28*(a h*b h) := by
    by_cases hh : h=0
    · subst h
      have hC := (lipCircle_coeff_norm_le g 0).trans (lipBoxAverage_norm_le f δ hδ)
      simp only [D,a,Int.natAbs_zero,Nat.cast_zero,zero_mul,Int.cast_zero,abs_zero,mul_zero,add_zero,if_pos]
      linarith
    · have hnat : (1:ℝ)≤h.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hh
      have habs : |(h:ℝ)|=(h.natAbs:ℝ) := by rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
      simp only [D,if_neg hh,zero_add]
      rw [← hgcoeff, habs]
      calc
        _ ≤ ‖fourierCoeff g h‖*(28*(h.natAbs:ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ = _ := by ring
  have hsumM := hD.add (hp.1.mul_left 28)
  have hsum : Summable (fun h : ℤ => ‖fourierCoeff g h‖*(16+12*|(h:ℝ)|)) :=
    hsumM.of_nonneg_of_le (fun _ => by positivity) hmaj
  refine ⟨hsum,?_⟩
  have hb := hsum.tsum_le_tsum hmaj hsumM
  rw [hD.tsum_add (hp.1.mul_left 28),tsum_mul_left] at hb
  have hDsum : (∑' h,D h)=16*‖f‖ :=
    (tsum_eq_single 0 (fun h hh => if_neg hh)).trans (if_pos rfl)
  rw [hDsum] at hb
  calc
    _ ≤ 16*‖f‖+28*(∑' h,a h*b h) := hb
    _ ≤ 16*‖f‖+28*(L/(4*Real.sqrt δ)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hprod (by norm_num))
    _ = _ := by ring

#print axioms lipBoxAverage_weighted_coeff
end SineSquareTail

/- SPDX-License-Identifier: MIT -/


set_option warningAsError true
noncomputable section
open Filter MeasureTheory AddCircle Set
open scoped Topology ENNReal
namespace SineSquareTail
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩

theorem lipCircleTest_zero_fourier (μ : Measure ℝ) [IsFiniteMeasure μ] :
    circleTestCLM μ (fourier 0)=(μ.real univ:ℂ) := by
  rw [circleTestCLM_apply]
  simp only [fourier_zero,integral_const,Complex.real_smul,mul_one]

theorem actualSquareMeasure_mass_upper_lip (n : ℕ) (hn : 0<n) :
    (actualSquareMeasure n).real univ≤(centeredSquareLimitMeasure).real univ+16/Real.pi^2 := by
  have h := actualSquareMeasure_fourier_error n hn 0
  rw [lipCircleTest_zero_fourier,lipCircleTest_zero_fourier,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    Int.cast_zero,abs_zero,mul_zero,add_zero] at h
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hc : 16/(Real.pi^2*(n:ℝ))≤16/Real.pi^2 := by
    rw [← div_div]
    exact div_le_self (by positivity) hn1
  linarith [(le_abs_self _).trans (h.trans hc)]

/-- Actual squared-error weak-circle rate O(n^-2/3) against every Lipschitz
continuous complex circle test, obtained by box smoothing and Parseval. -/
theorem actualSquareMeasure_Lipschitz_rate (n : ℕ) (hn : 0<n)
    (f : C(SquareUnitCircle,ℂ)) (L : ℝ) (hL : 0≤L)
    (hlip : ∀ (x : SquareUnitCircle) (t : ℝ), ‖f (x+(t:SquareUnitCircle))-f x‖≤L*|t|) :
    ‖(∫ x,f (x:SquareUnitCircle) ∂actualSquareMeasure n)-
      (∫ x,f (x:SquareUnitCircle) ∂centeredSquareLimitMeasure)‖ ≤
    (16*‖f‖/Real.pi^2+(2*centeredSquareLimitMeasure.real univ+23/Real.pi^2)*L)*(n:ℝ)^(-(2/3):ℝ) := by
  let δ := (n:ℝ)^(-(2/3):ℝ)
  have hn0 : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hδ : 0<δ := Real.rpow_pos_of_pos hn0 _
  have hδ1 : δ≤1 := by
    have h := Real.rpow_le_rpow_of_exponent_le hn1 (show -(2/3:ℝ)≤0 by norm_num)
    simpa [δ] using h
  let g : C(SquareUnitCircle,ℂ) := lipBoxAverage f δ
  have happ := lipBoxAverage_uniform_error f δ L hδ hL hlip
  have happ' : ‖f-g‖≤L*δ := by rw [norm_sub_rev]; exact happ
  have hw := lipBoxAverage_weighted_coeff f δ L hδ hδ1 hL hlip
  have hsum : Summable (fun h : ℤ => ‖fourierCoeff g h‖*squareFourierWeight h) := hw.1
  have hs : Summable (fourierCoeff g) := by
    apply Summable.of_norm
    exact hsum.of_nonneg_of_le (fun _ => norm_nonneg _) (fun h => le_mul_of_one_le_right (norm_nonneg _) (by
      unfold squareFourierWeight
      linarith [abs_nonneg (h:ℝ)]))
  let D := circleTestCLM (actualSquareMeasure n)-circleTestCLM centeredSquareLimitMeasure
  have hg : ‖D g‖≤(16*‖f‖+7*L/Real.sqrt δ)/(Real.pi^2*(n:ℝ)) := by
    have h := actualSquareMeasure_fourier_series_error n hn (fourierCoeff g) g
      (hasSum_fourier_series_of_summable hs) hsum
    exact h.trans (div_le_div_of_nonneg_right hw.2 (by positivity))
  let V := centeredSquareLimitMeasure.real univ
  have hV : 0≤V := by dsimp [V,Measure.real];positivity
  have hD : ‖D‖≤2*V+16/Real.pi^2 := by
    calc
      _ ≤ ‖circleTestCLM (actualSquareMeasure n)‖+‖circleTestCLM centeredSquareLimitMeasure‖ := norm_sub_le _ _
      _ ≤ (actualSquareMeasure n).real univ+V :=
        add_le_add (norm_circleTestCLM_le _) (norm_circleTestCLM_le _)
      _ ≤ _ := by linarith [actualSquareMeasure_mass_upper_lip n hn]
  have hdiff : ‖D (f-g)‖≤(2*V+16/Real.pi^2)*(L*δ) := by
    exact (D.le_opNorm _).trans (mul_le_mul hD happ' (norm_nonneg _) (by positivity))
  have hδsqrt : Real.sqrt δ=(n:ℝ)^(-(1/3):ℝ) := by
    unfold δ
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hn0.le]
    congr 1
    ring
  have hmul : Real.sqrt δ*(n:ℝ)=(n:ℝ)^(2/3:ℝ) := by
    rw [hδsqrt]
    calc
      _ = (n:ℝ)^(-(1/3):ℝ)*(n:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hn0];congr 1;ring
  have hscale : 1/(Real.sqrt δ*(n:ℝ))=δ := by
    rw [hmul,one_div,← Real.rpow_neg hn0.le]
  have hrecip : 1/(n:ℝ)≤δ := by
    rw [one_div,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (-1:ℝ)≤ -(2/3:ℝ))
  change ‖D f‖≤_
  have he : D f=D (f-g)+D g := by rw [map_sub,sub_add_cancel]
  rw [he]
  calc
    _ ≤ ‖D (f-g)‖+‖D g‖ := norm_add_le _ _
    _ ≤ (2*V+16/Real.pi^2)*(L*δ)+(16*‖f‖+7*L/Real.sqrt δ)/(Real.pi^2*(n:ℝ)) :=
      add_le_add hdiff hg
    _ = (2*V+16/Real.pi^2)*L*δ+(16*‖f‖/Real.pi^2)*(1/(n:ℝ))+
      (7*L/Real.pi^2)*(1/(Real.sqrt δ*(n:ℝ))) := by ring
    _ ≤ (2*V+16/Real.pi^2)*L*δ+(16*‖f‖/Real.pi^2)*δ+(7*L/Real.pi^2)*δ := by
      rw [hscale]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hrecip (by positivity))) le_rfl
    _ = _ := by dsimp [V,δ];ring

#print axioms actualSquareMeasure_mass_upper_lip
#print axioms actualSquareMeasure_Lipschitz_rate
end SineSquareTail
