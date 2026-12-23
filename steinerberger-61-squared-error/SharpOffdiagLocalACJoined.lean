/- SPDX-License-Identifier: MIT -/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set intervalIntegral
namespace SineSharpLower

/-- An oscillating cosine integral against any absolutely continuous real
amplitude. No continuous derivative assumption is necessary. -/
theorem oscillatory_cos_integral_AC (f : ℝ→ℝ) (a b ω φ : ℝ) (hab : a≤b)
    (hω : ω≠0) (hf : AbsolutelyContinuousOnInterval f a b) :
    |∫ x in a..b, f x*Real.cos (ω*x+φ)| ≤
      (|f a|+|f b|+(∫ x in a..b, |deriv f x|))/|ω| := by
  let g := fun x : ℝ=>Real.sin (ω*x+φ)
  have hg : AbsolutelyContinuousOnInterval g a b := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    dsimp [g]
    fun_prop
  have hd (x : ℝ) : deriv g x=ω*Real.cos (ω*x+φ) := by
    have h := (((hasDerivAt_id x).const_mul ω).add_const φ).sin
    simpa only [g,id_eq,mul_one,mul_comm] using h.deriv
  have hi := hf.integral_mul_deriv_eq_deriv_mul hg
  simp_rw [hd,show ∀ x, f x*(ω*Real.cos (ω*x+φ))=ω*(f x*Real.cos (ω*x+φ)) by intro x; ring] at hi
  rw [intervalIntegral.integral_const_mul] at hi
  have hbound : |∫ x in a..b, deriv f x*g x| ≤ ∫ x in a..b, |deriv f x| := by
    have hF (x : ℝ) : ‖deriv f x*g x‖≤|deriv f x| := by
      rw [Real.norm_eq_abs,abs_mul]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans_eq (mul_one _)
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le (f:=fun x=>deriv f x*g x) hab
      (Eventually.of_forall fun x _=>hF x) hf.intervalIntegrable_deriv.abs
  have h : |ω| *|∫ x in a..b, f x*Real.cos (ω*x+φ)| ≤
      |f a|+|f b|+(∫ x in a..b,|deriv f x|) := by
    rw [← abs_mul,hi]
    calc
      _ ≤ |f b*g b-f a*g a|+|∫ x in a..b,deriv f x*g x| := abs_sub _ _
      _ ≤ |f b*g b|+|f a*g a|+(∫ x in a..b,|deriv f x|) := add_le_add (abs_sub _ _) hbound
      _ ≤ _ := by
        have ht (x : ℝ) : |f x*g x|≤|f x| := by
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans_eq (mul_one _)
        linarith [ht a,ht b]
  apply (le_div_iff₀ (abs_pos.mpr hω)).2
  linarith

theorem oscillatory_sin_integral_AC (f : ℝ→ℝ) (a b ω φ : ℝ) (hab : a≤b)
    (hω : ω≠0) (hf : AbsolutelyContinuousOnInterval f a b) :
    |∫ x in a..b, f x*Real.sin (ω*x+φ)| ≤
      (|f a|+|f b|+(∫ x in a..b, |deriv f x|))/|ω| := by
  have h := oscillatory_cos_integral_AC f a b ω (φ-Real.pi/2) hab hω hf
  simp_rw [show ∀ x, ω*x+(φ-Real.pi/2)=ω*x+φ-Real.pi/2 by intro x; ring,Real.cos_sub_pi_div_two] at h
  exact h

#print axioms oscillatory_cos_integral_AC
#print axioms oscillatory_sin_integral_AC
end SineSharpLower

/- SPDX-License-Identifier: MIT -/
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set intervalIntegral
namespace SineSharpLower

/-- One-sided oscillatory estimate at a root r, where the amplitude has a
simple pole and its a.e. derivative has a double pole. Works uniformly for
Lipschitz tests after a smooth denominator is removed. -/
theorem oscillatory_pole_bound (f : ℝ→ℝ) (r a b ω φ C : ℝ)
    (hra : r<a) (hab : a≤b) (hω : ω≠0) (_hC : 0≤C)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hval : ∀ x∈Icc a b, |f x|≤ C/(x-r))
    (hder : ∀ᵐ x, x∈Ioc a b → |deriv f x|≤C/(x-r)^2) :
    |∫ x in a..b, f x*Real.cos (ω*x+φ)|≤2*C/(|ω| *(a-r)) := by
  have hrb : r<b := hra.trans_le hab
  have hA : 0<a-r := sub_pos.mpr hra
  have hB : 0<b-r := sub_pos.mpr hrb
  have hi : IntervalIntegrable (fun x : ℝ=>C/(x-r)^2) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
      (fun x hx=>pow_ne_zero _ (sub_pos.mpr (hra.trans_le hx.1)).ne')
  have hI : (∫ x in a..b, C/(x-r)^2) = C*(1/(a-r)-1/(b-r)) := by
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul]
    have hh := intervalIntegral.integral_comp_sub_right (f:=fun x : ℝ=>(x^2)⁻¹) (a:=a) (b:=b) r
    rw [hh]
    have hzero : (0:ℝ)∉uIcc (a-r) (b-r) := by rw [uIcc_of_le (by linarith)]; simp [not_le.mpr hA]
    have hz := integral_zpow (a:=a-r) (b:=b-r) (n:=(-2:ℤ)) (Or.inr ⟨by norm_num,hzero⟩)
    norm_num [zpow_neg,zpow_natCast] at hz
    congr 1
    calc
      _ = ((b-r)⁻¹ - (a-r)⁻¹)/(-1:ℝ) := by simpa [inv_pow] using hz
      _ = _ := by ring
  have hderInt : (∫ x in a..b, |deriv f x|)≤C*(1/(a-r)-1/(b-r)) := by
    rw [← hI]
    rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab]
    apply setIntegral_mono_ae_restrict hf.intervalIntegrable_deriv.abs.1 hi.1
    exact (ae_restrict_iff' measurableSet_Ioc).2 hder
  have hvalA := hval a ⟨le_rfl,hab⟩
  have hvalB := hval b ⟨hab,le_rfl⟩
  refine (oscillatory_cos_integral_AC f a b ω φ hab hω hf).trans ?_
  -- The end-point terms and derivative integral telescope.
  have he : 2*C/(|ω| *(a-r))=(2*C/(a-r))/|ω| := by rw [div_div,mul_comm |ω| (a-r)]
  rw [he]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  exact (add_le_add (add_le_add hvalA hvalB) hderInt).trans_eq (by ring)

#print axioms oscillatory_pole_bound
end SineSharpLower

namespace SineSharpLower

/-- A common root is cancelled by a zero of an arbitrary Lipschitz test.
For a smooth double-pole denominator this yields exactly the simple-pole
and double-pole derivative assumptions of oscillatory_pole_bound. -/
theorem oscillatory_common_root_test (ψ q : ℝ→ℝ) (L : NNReal)
    (r a b ω φ A B : ℝ) (hra : r<a) (hab : a≤b) (hω : ω≠0)
    (hA : 0≤A) (hB : 0≤B) (hψ : LipschitzWith L ψ) (hroot : ψ r=0)
    (hq : AbsolutelyContinuousOnInterval q a b)
    (hqval : ∀ x∈Icc a b, |q x|≤A/(x-r)^2)
    (hqder : ∀ᵐ x, x∈Ioc a b → |deriv q x|≤B/(x-r)^3) :
    |∫ x in a..b, (ψ x*q x)*Real.cos (ω*x+φ)|≤2*((L:ℝ)*(A+B))/(|ω| *(a-r)) := by
  have hψAC : AbsolutelyContinuousOnInterval ψ a b :=
    hψ.lipschitzOnWith.absolutelyContinuousOnInterval
  have hψval (x : ℝ) (hx : x∈Icc a b) : |ψ x|≤(L:ℝ)*(x-r) := by
    have hh := hψ.dist_le_mul x r
    rw [Real.dist_eq,Real.dist_eq,hroot,sub_zero,abs_of_nonneg (sub_nonneg.mpr (hra.le.trans hx.1))] at hh
    exact hh
  have hψder (x : ℝ) : |deriv ψ x|≤(L:ℝ) := by
    simpa only [Real.norm_eq_abs] using (norm_deriv_le_of_lipschitz (x₀:=x) hψ)
  have hC : 0≤(L:ℝ)*(A+B) := by positivity
  apply oscillatory_pole_bound (fun x=>ψ x*q x) r a b ω φ _ hra hab hω hC (hψAC.fun_mul hq)
  · intro x hx
    have hxR : 0<x-r := sub_pos.mpr (hra.trans_le hx.1)
    rw [abs_mul]
    calc
      _ ≤ (L:ℝ)*(x-r)*(A/(x-r)^2) :=
        mul_le_mul (hψval x hx) (hqval x hx) (abs_nonneg _) (by positivity)
      _ = (L:ℝ)*A/(x-r) := by field_simp
      _ ≤ _ := by gcongr; linarith
  · filter_upwards [hψAC.ae_differentiableAt,hq.ae_differentiableAt,hqder] with x hψD hqD hqD' hx
    have hxI : x∈Icc a b := Ioc_subset_Icc_self hx
    have hxU : x∈uIcc a b := by simpa [uIcc_of_le hab] using hxI
    have hxR : 0<x-r := sub_pos.mpr (hra.trans hx.1)
    have hD := (hψD hxU).hasDerivAt.mul (hqD hxU).hasDerivAt
    change |deriv (ψ*q) x|≤_
    rw [hD.deriv]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    calc
      _ ≤ (L:ℝ)*(A/(x-r)^2) + (L:ℝ)*(x-r)*(B/(x-r)^3) := by
        exact add_le_add (mul_le_mul (hψder x) (hqval x hxI) (abs_nonneg _) (by positivity))
          (mul_le_mul (hψval x hxI) (hqD' hx) (abs_nonneg _) (by positivity))
      _ = _ := by field_simp

#print axioms oscillatory_common_root_test
end SineSharpLower

/- SPDX-License-Identifier: MIT -/
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set intervalIntegral
namespace SineSharpLower

def leadDen (p q x : ℝ) : ℝ := (Real.sin (p*x)*Real.sin (q*x))⁻¹

theorem leadDen_hasDerivAt (p q x : ℝ) (hp : Real.sin (p*x)≠0) (hq : Real.sin (q*x)≠0) :
    HasDerivAt (leadDen p q)
      (-(p*Real.cos (p*x)/(Real.sin (p*x)^2*Real.sin (q*x)))-
        q*Real.cos (q*x)/(Real.sin (p*x)*Real.sin (q*x)^2)) x := by
  have h₁ : HasDerivAt (fun t : ℝ=>Real.sin (p*t)) (p*Real.cos (p*x)) x := by
    simpa only [id_eq,mul_one,mul_comm] using ((hasDerivAt_id x).const_mul p).sin
  have h₂ : HasDerivAt (fun t : ℝ=>Real.sin (q*t)) (q*Real.cos (q*x)) x := by
    simpa only [id_eq,mul_one,mul_comm] using ((hasDerivAt_id x).const_mul q).sin
  have h : HasDerivAt (leadDen p q)
      (-(p*Real.cos (p*x)*Real.sin (q*x)+Real.sin (p*x)*(q*Real.cos (q*x)))/(Real.sin (p*x)*Real.sin (q*x))^2) x :=
    (h₁.mul h₂).inv (mul_ne_zero hp hq)
  convert h using 1
  field_simp [hp,hq]
  ring

/-- Double-pole sine denominator bound at a common root, formulated in
terms of positive linear lower bounds for each sine. -/
theorem leadDen_common_bounds (p q P Q x : ℝ) (hp : 0≤p) (hq : 0≤q)
    (hP : 0<P) (hQ : 0<Q) (hx : 0<x)
    (hsP : P*x≤Real.sin (p*x)) (hsQ : Q*x≤Real.sin (q*x)) :
    |leadDen p q x|≤(1/(P*Q))/x^2 ∧
    |deriv (leadDen p q) x|≤(p/(P^2*Q)+q/(P*Q^2))/x^3 := by
  let s := Real.sin (p*x)
  let t := Real.sin (q*x)
  have hs : 0<s := (mul_pos hP hx).trans_le hsP
  have ht : 0<t := (mul_pos hQ hx).trans_le hsQ
  constructor
  · change |(s*t)⁻¹|≤_
    rw [abs_of_pos (inv_pos.mpr (mul_pos hs ht)),← one_div]
    have hmul := mul_le_mul hsP hsQ (show 0≤Q*x by positivity) hs.le
    calc
      _ ≤ 1/((P*x)*(Q*x)) := one_div_le_one_div_of_le (by positivity) hmul
      _ = _ := by rw [div_div]; congr 1; ring
  · rw [(leadDen_hasDerivAt p q x hs.ne' ht.ne').deriv]
    change |-(p*Real.cos (p*x)/(s^2*t))-q*Real.cos (q*x)/(s*t^2)|≤_
    refine (abs_sub _ _).trans ?_
    rw [abs_neg,abs_div,abs_div,abs_of_pos (by positivity : 0<s^2*t),abs_of_pos (by positivity : 0<s*t^2),
      abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg hq]
    have hP2 : (P*x)^2≤s^2 := pow_le_pow_left₀ (by positivity) hsP _
    have hQ2 : (Q*x)^2≤t^2 := pow_le_pow_left₀ (by positivity) hsQ _
    have hD1 := mul_le_mul hP2 hsQ (show 0≤Q*x by positivity) (sq_nonneg s)
    have hD2 := mul_le_mul hsP hQ2 (sq_nonneg (Q*x)) hs.le
    calc
      _ ≤ p/(s^2*t)+q/(s*t^2) := by
        apply add_le_add
        · apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith [mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (p*x)) hp]
        · apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith [mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (q*x)) hq]
      _ ≤ p/((P*x)^2*(Q*x))+q/((P*x)*(Q*x)^2) := by
        exact add_le_add (div_le_div_of_nonneg_left hp (by positivity) hD1)
          (div_le_div_of_nonneg_left hq (by positivity) hD2)
      _ = _ := by field_simp [hP.ne',hQ.ne',hx.ne']

/-- A common-root oscillation: test Lipschitz, zero at origin, two
nonresonant sine factors with linear lower bounds. -/
theorem oscillatory_common_lead_den (ψ : ℝ→ℝ) (L : NNReal)
    (p q P Q a b ω φ : ℝ) (hp : 0≤p) (hq : 0≤q) (hP : 0<P) (hQ : 0<Q)
    (ha : 0<a) (hab : a≤b) (hω : ω≠0) (hψ : LipschitzWith L ψ) (hroot : ψ 0=0)
    (hS : ∀ x∈Icc a b, P*x≤Real.sin (p*x) ∧ Q*x≤Real.sin (q*x)) :
    |∫ x in a..b, (ψ x*leadDen p q x)*Real.cos (ω*x+φ)| ≤
      2*((L:ℝ)*(1/(P*Q)+(p/(P^2*Q)+q/(P*Q^2))))/(|ω| *a) := by
  have hs0 (x : ℝ) (hx : x∈Icc a b) : Real.sin (p*x)≠0 := 
    ((mul_pos hP (ha.trans_le hx.1)).trans_le (hS x hx).1).ne'
  have ht0 (x : ℝ) (hx : x∈Icc a b) : Real.sin (q*x)≠0 :=
    ((mul_pos hQ (ha.trans_le hx.1)).trans_le (hS x hx).2).ne'
  have hAC : AbsolutelyContinuousOnInterval (leadDen p q) a b := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    rw [uIcc_of_le hab]
    unfold leadDen
    exact (by fun_prop : ContDiffOn ℝ 1 (fun x : ℝ=>Real.sin (p*x)*Real.sin (q*x)) (Icc a b)).inv
      (fun x hx=>mul_ne_zero (hs0 x hx) (ht0 x hx))
  have hval (x : ℝ) (hx : x∈Icc a b) : |leadDen p q x|≤(1/(P*Q))/(x-0)^2 := by
    simpa only [sub_zero] using (leadDen_common_bounds p q P Q x hp hq hP hQ
      (ha.trans_le hx.1) (hS x hx).1 (hS x hx).2).1
  have hder : ∀ᵐ x, x∈Ioc a b → |deriv (leadDen p q) x|≤(p/(P^2*Q)+q/(P*Q^2))/(x-0)^3 := by
    filter_upwards [] with x hx
    have hxI : x∈Icc a b := Ioc_subset_Icc_self hx
    simpa only [sub_zero] using (leadDen_common_bounds p q P Q x hp hq hP hQ
      (ha.trans_le hxI.1) (hS x hxI).1 (hS x hxI).2).2
  have h := oscillatory_common_root_test ψ (leadDen p q) L 0 a b ω φ
    (1/(P*Q)) (p/(P^2*Q)+q/(P*Q^2)) ha hab hω (by positivity) (by positivity)
    hψ hroot hAC hval hder
  simpa only [sub_zero] using h

#print axioms leadDen_hasDerivAt
#print axioms leadDen_common_bounds
#print axioms oscillatory_common_lead_den
end SineSharpLower
