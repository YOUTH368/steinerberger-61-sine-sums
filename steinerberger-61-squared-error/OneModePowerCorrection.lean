/- SPDX-License-Identifier: MIT -/
import OneModeActualScalarLimit
import SuperquadraticGroupMixing
import GeneralLpWindow
import Mathlib.Analysis.InnerProductSpace.NormPow
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter Asymptotics
open scoped Topology
namespace SingleModeSuperquadratic
open SineSquareTail Stein61 Stein61Rate Stein61Fourier

def scaledPowerCorrection (p : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  (n:ℝ)*(|cosTailError n (y/(n:ℝ))|^p-|cosTailErrorProfile y|^p)

def powerCorrectionLimit (p y : ℝ) : ℝ :=
  (p* |cosTailErrorProfile y|^(p-2)*cosTailErrorProfile y)*(Real.cos (2*Real.pi*y)/2)

/-- The exact scaled actual p-power correction, including zeros of the
microscopic profile (p>1 makes abs^p differentiable there). -/
theorem actual_power_correction_pointwise (p : ℝ) (hp : 1<p) (y : ℝ) (hy : y≠0) :
    Tendsto (fun n=>scaledPowerCorrection p n y) atTop (𝓝 (powerCorrectionLimit p y)) := by
  let a := cosTailErrorProfile y
  let x (n : ℕ) := cosTailError n (y/(n:ℝ))
  let d := p* |a|^(p-2)*a
  let R (n : ℕ) := |x n|^p-|a|^p-(x n-a)*d
  have hX : Tendsto x atTop (𝓝 a) := cosTailError_scaled_tendsto y hy
  have ht : Tendsto (fun n : ℕ=>(n:ℝ)*(x n-a)) atTop (𝓝 (Real.cos (2*Real.pi*y)/2)) :=
    actual_scalar_first_correction_limit y hy
  have hR : R =o[atTop] (fun n=>x n-a) := by
    have h := (hasDerivAt_abs_rpow a hp).isLittleO.comp_tendsto hX
    simpa only [Function.comp_def,smul_eq_mul,R,d] using h
  have hquot := hR.tendsto_div_nhds_zero
  have hprod := hquot.mul ht
  rw [zero_mul] at hprod
  have hscaled : Tendsto (fun n : ℕ=>(n:ℝ)*R n) atTop (𝓝 0) := by
    apply hprod.congr'
    filter_upwards [hR.eventually_mul_div_cancel] with n hn
    change R n/(x n-a)*(x n-a)=R n at hn
    change (R n/(x n-a))*((n:ℝ)*(x n-a))=(n:ℝ)*R n
    rw [mul_comm (n:ℝ),←mul_assoc,hn,mul_comm]
  have hsum := hscaled.add (ht.mul_const d)
  simp only [zero_add] at hsum
  have he : powerCorrectionLimit p y = (Real.cos (2*Real.pi*y)/2)*d := by
    unfold powerCorrectionLimit d a;ring
  rw [he]
  apply hsum.congr'
  apply Eventually.of_forall
  intro n
  unfold scaledPowerCorrection R x a d
  ring

/-- Convex mean-power envelope by two times the max. A deliberately
nonoptimised factor is sufficient for the DCT majorant. -/
theorem add_rpow_le_two_rpow_sum (a b q : ℝ) (ha : 0≤a) (hb : 0≤b) (hq : 0≤q) :
    (a+b)^q≤(2:ℝ)^q*(a^q+b^q) := by
  by_cases h : a≤b
  · calc
      _ ≤ (2*b)^q := Real.rpow_le_rpow (by positivity) (by linarith) hq
      _ = (2:ℝ)^q*b^q := Real.mul_rpow (by norm_num) hb
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg ha _)) (by positivity)
  · calc
      _ ≤ (2*a)^q := Real.rpow_le_rpow (by positivity) (by linarith) hq
      _ = (2:ℝ)^q*a^q := Real.mul_rpow (by norm_num) ha
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hb _)) (by positivity)

/-- The moving interval cutoff turns the n^{1-p} error term into one
global integrable power envelope; no separate moving-tail DCT assumption. -/
theorem reciprocal_power_le_profile_envelope (p y : ℝ) (hp : 2<p) (hy : y≠0)
    (n : ℕ) (hn : 2≤n) (hyN : |y|≤(n:ℝ)/2) :
    (n:ℝ)^(1-p)≤localLpEnvelope (p-1) y := by
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have hn0 : 0<(n:ℝ) := by positivity
  by_cases hy1 : |y|≤1
  · have h : (n:ℝ)^(1-p)≤1 := by
      simpa using Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<1) hn1 (by linarith : 1-p≤0)
    exact h.trans (localLpEnvelope_ge_one (p-1) y (by linarith) hy hy1)
  · unfold localLpEnvelope
    rw [if_neg hy1]
    have he : -(p-1)=1-p := by ring
    rw [he]
    exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hy) (by linarith) (by linarith)

/-- Common pointwise superquadratic correction majorant on the entire
microscopic half-cell. Uses the existing exact uniform O(1/n) scalar estimate. -/
theorem actual_power_correction_envelope (p : ℝ) (hp : 2<p)
    (n : ℕ) (hn : 2≤n) (y : ℝ) (hy : y≠0) (hyN : |y|≤(n:ℝ)/2) :
    |scaledPowerCorrection p n y|≤p*(1+Real.pi^2/24)*(2:ℝ)^(p-1)*
      (1+(1+Real.pi^2/24)^(p-1))*localLpEnvelope (p-1) y := by
  let a := cosTailErrorProfile y
  let b := cosTailError n (y/(n:ℝ))
  let K : ℝ := 1+Real.pi^2/24
  have hK : 0<K := by unfold K;positivity
  have hn0 : 0<(n:ℝ) := by positivity
  have hh : |a-b|≤K/(n:ℝ) := by
    rw [abs_sub_comm]
    exact SuperquadraticMidpointActual.cosineTailError_uniform_midpoint n (by omega) y hy
      ((div_le_iff₀ hn0).2 (by linarith))
  let R := |a|+K/(n:ℝ)
  have hR : 0≤R := by unfold R;positivity
  have ha : |a|≤R := le_add_of_nonneg_right (by positivity)
  have hab : |b-a|≤K/(n:ℝ) := (abs_sub_comm b a).le.trans hh
  have hb : |b|≤R := by
    have hc := (abs_sub_abs_le_abs_sub b a).trans hab
    unfold R
    linarith
  have hd : abs (|b| - |a|)≤K/(n:ℝ) :=
    (abs_abs_sub_abs_le_abs_sub b a).trans hab
  have hdiff := SuperquadraticMixing.rpow_difference_le (by linarith : 1≤p)
    ⟨abs_nonneg _,hb⟩ ⟨abs_nonneg _,ha⟩
  have hrpow := add_rpow_le_two_rpow_sum |a| (K/(n:ℝ)) (p-1) (abs_nonneg _) (by positivity) (by linarith)
  have hP := cosTailErrorProfile_power_bound (p-1) (by linarith) y hy
  have hE := reciprocal_power_le_profile_envelope p y hp hy n hn hyN
  have hKpow : 0≤K^(p-1) := Real.rpow_nonneg hK.le _
  have hKterm : (K/(n:ℝ))^(p-1)≤K^(p-1)*localLpEnvelope (p-1) y := by
    rw [Real.div_rpow hK.le hn0.le,div_eq_mul_inv,←Real.rpow_neg hn0.le,
      show -(p-1)=1-p by ring]
    exact mul_le_mul_of_nonneg_left hE hKpow
  change |(n:ℝ)*(|b|^p-|a|^p)|≤_
  rw [abs_mul,abs_of_pos hn0]
  calc
    _ ≤ (n:ℝ)*(p*R^(p-1)*(K/(n:ℝ))) :=
      mul_le_mul_of_nonneg_left (hdiff.trans
        (mul_le_mul_of_nonneg_left hd (by positivity))) hn0.le
    _ = p*K*R^(p-1) := by field_simp [hn0.ne']
    _ ≤ p*K*((2:ℝ)^(p-1)*(|a|^(p-1)+(K/(n:ℝ))^(p-1))) :=
      mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ ≤ p*K*((2:ℝ)^(p-1)*(localLpEnvelope (p-1) y+
        K^(p-1)*localLpEnvelope (p-1) y)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hP hKterm) (by positivity))
        (by positivity)
    _ = _ := by unfold K;ring

#print axioms actual_power_correction_pointwise
#print axioms reciprocal_power_le_profile_envelope
#print axioms actual_power_correction_envelope
end SingleModeSuperquadratic
