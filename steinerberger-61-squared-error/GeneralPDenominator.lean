/- SPDX-License-Identifier: MIT -/
import Mathlib
set_option warningAsError true
noncomputable section
open MeasureTheory Filter Topology
namespace SineGeneralP

def leadCoeff (k : ℕ) : ℝ := 1/(Real.pi*((k:ℝ)+1)^2)
def scaledCoeff (q : ℝ) (k : ℕ) : ℝ :=
  q^2 * (4/(Real.pi*(4*(q*((k:ℝ)+1))^2-1)))

theorem leadCoeff_nonneg (k : ℕ) : 0 ≤ leadCoeff k := by
  unfold leadCoeff
  positivity

theorem scaledCoeff_delta_bound {q : ℝ} (hq : 1 ≤ q) (k : ℕ) :
    0 ≤ scaledCoeff q k-leadCoeff k ∧
    scaledCoeff q k-leadCoeff k ≤ (1/(3*Real.pi*q^2))*(1/((k:ℝ)+1)^4) := by
  let x : ℝ := (k:ℝ)+1
  have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hx0 : 0 < x := by linarith
  have hq0 : 0 < q := by linarith
  have hqx : 1 ≤ q*x := one_le_mul_of_one_le_of_one_le hq hx
  have h1 : 1 ≤ (q*x)^2 := by nlinarith
  have hD : 0 < 4*(q*x)^2-1 := by linarith
  have hpi := Real.pi_pos
  have he : scaledCoeff q k-leadCoeff k = 1/(Real.pi*x^2*(4*(q*x)^2-1)) := by
    unfold scaledCoeff leadCoeff
    change q^2*(4/(Real.pi*(4*(q*x)^2-1)))-1/(Real.pi*x^2)=_
    field_simp [hpi.ne',hx0.ne',hD.ne']
    ring_nf
    have hden : -1+q^2*x^2*4 ≠ 0 := by nlinarith [h1]
    field_simp [hden]
    ring
  rw [he]
  constructor
  · positivity
  · have hden : Real.pi*x^2*(3*q^2*x^2) ≤ Real.pi*x^2*(4*(q*x)^2-1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [h1]
    calc
      _ ≤ 1/(Real.pi*x^2*(3*q^2*x^2)) :=
        one_div_le_one_div_of_le (by positivity) hden
      _ = _ := by
        change _ = 1/(3*Real.pi*q^2)*(1/x^4)
        field_simp [hpi.ne',hq0.ne',hx0.ne']

theorem scaledCoeff_le_four_thirds {q : ℝ} (hq : 1 ≤ q) (k : ℕ) :
    leadCoeff k ≤ scaledCoeff q k ∧ scaledCoeff q k ≤ (4/3)*leadCoeff k := by
  let x : ℝ := (k:ℝ)+1
  have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hx0 : 0 < x := by linarith
  have hq0 : 0 < q := by linarith
  have hqx : 1 ≤ q*x := one_le_mul_of_one_le_of_one_le hq hx
  have h1 : 1 ≤ (q*x)^2 := by nlinarith
  have hD : 0 < 4*(q*x)^2-1 := by linarith
  have hpi := Real.pi_pos
  constructor
  · exact sub_nonneg.mp (scaledCoeff_delta_bound hq k).1
  · have hd : 3*q^2*x^2 ≤ 4*(q*x)^2-1 := by nlinarith [h1]
    have hden : 3*Real.pi*q^2*x^2 ≤ Real.pi*(4*(q*x)^2-1) := by
      nlinarith [mul_le_mul_of_nonneg_left hd hpi.le]
    unfold scaledCoeff leadCoeff
    change q^2*(4/(Real.pi*(4*(q*x)^2-1))) ≤ (4/3)*(1/(Real.pi*x^2))
    calc
      _ ≤ q^2*(4/(3*Real.pi*q^2*x^2)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden) (sq_nonneg q)
      _ = _ := by field_simp [hpi.ne',hq0.ne',hx0.ne']

private theorem shifted_square_hasSum :
    HasSum (fun k : ℕ => 1/((k:ℝ)+1)^2) (Real.pi^2/6) := by
  have hs := (summable_nat_add_iff 1).2 hasSum_zeta_two.summable
  have ht := hasSum_zeta_two.summable.tsum_eq_zero_add
  rw [hasSum_zeta_two.tsum_eq] at ht
  simp only [Nat.cast_zero,zero_pow (by decide : (2:ℕ) ≠ 0),div_zero,zero_add,
    Nat.cast_add,Nat.cast_one] at ht
  have hh : Summable (fun k : ℕ => 1/((k:ℝ)+1)^2) := by
    simpa only [Nat.cast_add,Nat.cast_one] using hs
  exact hh.hasSum_iff.mpr ht.symm

private theorem shifted_fourth_hasSum :
    HasSum (fun k : ℕ => 1/((k:ℝ)+1)^4) (Real.pi^4/90) := by
  have hs := (summable_nat_add_iff 1).2 hasSum_zeta_four.summable
  have ht := hasSum_zeta_four.summable.tsum_eq_zero_add
  rw [hasSum_zeta_four.tsum_eq] at ht
  simp only [Nat.cast_zero,zero_pow (by decide : (4:ℕ) ≠ 0),div_zero,zero_add,
    Nat.cast_add,Nat.cast_one] at ht
  have hh : Summable (fun k : ℕ => 1/((k:ℝ)+1)^4) := by
    simpa only [Nat.cast_add,Nat.cast_one] using hs
  exact hh.hasSum_iff.mpr ht.symm

theorem leadCoeff_hasSum : HasSum leadCoeff (Real.pi/6) := by
  have h := shifted_square_hasSum.mul_left (1/Real.pi)
  have hval : (1/Real.pi)*(Real.pi^2/6)=Real.pi/6 := by field_simp [Real.pi_ne_zero]
  rw [hval] at h
  apply h.congr_fun
  intro k
  unfold leadCoeff
  field_simp [Real.pi_ne_zero]

/-- Exact real-variable scaling of the p-th power mass, at a denominator q.
    The formula itself does not require a special kernel. -/
def powerMass (p : ℝ) (f : ℝ → ℝ) : ℝ := ∫ x : ℝ, |f x|^p

theorem rescaled_powerMass (p : ℝ) {q : ℝ} (hq : 0 < q) (f : ℝ → ℝ) :
    powerMass p (fun x => q^2*f (q⁻¹*x)) = q^(2*p+1)*powerMass p f := by
  unfold powerMass
  have he (x : ℝ) : |q^2*f (q⁻¹*x)|^p = (q^2)^p * |f (q⁻¹*x)|^p := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg q),Real.mul_rpow (sq_nonneg q) (abs_nonneg _)]
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_inv_mul_left (fun y => |f y|^p) q,abs_of_pos hq,smul_eq_mul]
  rw [← Real.rpow_natCast q 2,← Real.rpow_mul hq.le]
  rw [Real.rpow_add hq,Real.rpow_one]
  push_cast
  ring

/-- Norm bound for an absolutely summable positive weighted profile in a
complete real normed space. -/
theorem weighted_profile_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (w : ℕ → ℝ) (f : ℕ → E) (C : ℝ)
    (hw : Summable w) (hw0 : ∀ k, 0 ≤ w k) (hf : ∀ k, ‖f k‖ ≤ C) :
    Summable (fun k => w k • f k) ∧ ‖∑' k, w k • f k‖ ≤ (∑' k,w k)*C := by
  have hN : Summable (fun k => ‖w k • f k‖) := by
    apply (hw.mul_right C).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro k
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw0 k)]
    exact mul_le_mul_of_nonneg_left (hf k) (hw0 k)
  refine ⟨Summable.of_norm hN,?_⟩
  calc
    _ ≤ ∑' k, ‖w k • f k‖ := norm_tsum_le_tsum_norm hN
    _ ≤ ∑' k, w k*C := hN.tsum_le_tsum (fun k => by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw0 k)]
        exact mul_le_mul_of_nonneg_left (hf k) (hw0 k)) (hw.mul_right C)
    _ = _ := hw.tsum_mul_right C

def leadProfile {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℕ → E) : E :=
  ∑' k, leadCoeff k • f k

def scaledProfile {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ) (f : ℕ → E) : E := ∑' k, scaledCoeff q k • f k

def deltaCoeff (q : ℝ) (k : ℕ) : ℝ := scaledCoeff q k-leadCoeff k

theorem scaledCoeff_summable_bound {q : ℝ} (hq : 1 ≤ q) :
    Summable (scaledCoeff q) ∧ (∑' k, scaledCoeff q k) ≤ 2*Real.pi/9 := by
  have hS := leadCoeff_hasSum.summable.mul_left (4/3:ℝ)
  have hs0 (k : ℕ) : 0 ≤ scaledCoeff q k :=
    (leadCoeff_nonneg k).trans (scaledCoeff_le_four_thirds hq k).1
  have hs := hS.of_nonneg_of_le hs0 (fun k => (scaledCoeff_le_four_thirds hq k).2)
  refine ⟨hs,?_⟩
  calc
    _ ≤ ∑' k, (4/3:ℝ)*leadCoeff k := hs.tsum_le_tsum
        (fun k => (scaledCoeff_le_four_thirds hq k).2) hS
    _ = _ := by rw [tsum_mul_left, leadCoeff_hasSum.tsum_eq]; ring

theorem deltaCoeff_summable_bound {q : ℝ} (hq : 1 ≤ q) :
    Summable (deltaCoeff q) ∧ (∑' k, deltaCoeff q k) ≤ Real.pi^3/(270*q^2) := by
  have hS := shifted_fourth_hasSum.summable.mul_left (1/(3*Real.pi*q^2))
  have hs := hS.of_nonneg_of_le (fun k => (scaledCoeff_delta_bound hq k).1)
    (fun k => (scaledCoeff_delta_bound hq k).2)
  refine ⟨hs,?_⟩
  calc
    _ ≤ ∑' k : ℕ, (1/(3*Real.pi*q^2))*(1/((k:ℝ)+1)^4) := hs.tsum_le_tsum
        (fun k => (scaledCoeff_delta_bound hq k).2) hS
    _ = _ := by
      rw [tsum_mul_left,shifted_fourth_hasSum.tsum_eq]
      have hq0 : 0 < q := by linarith
      field_simp [Real.pi_ne_zero,hq0.ne']
      norm_num

/-- Uniform profile approximation after coefficient rescaling; the abstract
Banach space can be a real Lp space for any p ≥ 1. -/
theorem profile_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℕ → E) {C q : ℝ} (hC : 0 ≤ C) (hq : 1 ≤ q)
    (hf : ∀ k, ‖f k‖ ≤ C) :
    ‖scaledProfile q f - leadProfile f‖ ≤ (Real.pi^3/(270*q^2))*C ∧
    ‖scaledProfile q f‖ ≤ (2*Real.pi/9)*C ∧ ‖leadProfile f‖ ≤ (2*Real.pi/9)*C := by
  have hs0 (k : ℕ) : 0 ≤ scaledCoeff q k :=
    (leadCoeff_nonneg k).trans (scaledCoeff_le_four_thirds hq k).1
  have hd0 (k : ℕ) : 0 ≤ deltaCoeff q k := (scaledCoeff_delta_bound hq k).1
  have hS := weighted_profile_norm (scaledCoeff q) f C
    (scaledCoeff_summable_bound hq).1 hs0 hf
  have hL := weighted_profile_norm leadCoeff f C leadCoeff_hasSum.summable leadCoeff_nonneg hf
  have hD := weighted_profile_norm (deltaCoeff q) f C
    (deltaCoeff_summable_bound hq).1 hd0 hf
  have hEq : scaledProfile q f - leadProfile f = ∑' k, deltaCoeff q k • f k := by
    unfold scaledProfile leadProfile
    rw [← hS.1.tsum_sub hL.1]
    apply tsum_congr
    intro k
    rw [deltaCoeff,sub_smul]
  refine ⟨?_,?_,?_⟩
  · rw [hEq]
    exact hD.2.trans (mul_le_mul_of_nonneg_right (deltaCoeff_summable_bound hq).2 hC)
  · exact hS.2.trans (mul_le_mul_of_nonneg_right (scaledCoeff_summable_bound hq).2 hC)
  · have hl : (∑' k,leadCoeff k) ≤ 2*Real.pi/9 := by
      rw [leadCoeff_hasSum.tsum_eq]
      linarith [Real.pi_pos]
    exact hL.2.trans (mul_le_mul_of_nonneg_right hl hC)

theorem real_rpow_difference_le {p x y B : ℝ} (hp : 1 ≤ p)
    (hx : x ∈ Set.Icc 0 B) (hy : y ∈ Set.Icc 0 B) :
    |x^p-y^p| ≤ p*B^(p-1)*|x-y| := by
  have hderiv (z : ℝ) : HasDerivAt (fun a : ℝ => a^p) (p*z^(p-1)) z :=
    Real.hasDerivAt_rpow_const (Or.inr hp)
  have hbound (z : ℝ) (hz : z ∈ Set.Icc 0 B) : ‖deriv (fun a : ℝ => a^p) z‖ ≤ p*B^(p-1) := by
    rw [(hderiv z).deriv,Real.norm_eq_abs,abs_of_nonneg (by positivity [hz.1])]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz.1 hz.2 (sub_nonneg.mpr hp)) (by linarith)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (f := fun a : ℝ => a^p) (s := Set.Icc 0 B)
    (fun z _ => (hderiv z).differentiableAt) hbound (convex_Icc 0 B) hy hx
  simpa only [Real.norm_eq_abs] using h

/-- The p-th power of the rescaled profile norm is approximated at explicit
order q⁻² for every fixed p≥1. -/
theorem profile_power_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℕ → E) {p C q : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C) (hq : 1 ≤ q)
    (hf : ∀ k, ‖f k‖ ≤ C) :
    |‖scaledProfile q f‖^p-‖leadProfile f‖^p| ≤
      p*((2*Real.pi/9)*C)^(p-1)*((Real.pi^3/(270*q^2))*C) := by
  obtain ⟨hd,hS,hL⟩ := profile_error f hC hq hf
  have he := real_rpow_difference_le hp
    (show ‖scaledProfile q f‖ ∈ Set.Icc 0 ((2*Real.pi/9)*C) from ⟨norm_nonneg _,hS⟩)
    (show ‖leadProfile f‖ ∈ Set.Icc 0 ((2*Real.pi/9)*C) from ⟨norm_nonneg _,hL⟩)
  refine he.trans ?_
  exact mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans hd)
    (by positivity : 0 ≤ p*((2*Real.pi/9)*C)^(p-1))

/-- Transfer the abstract profile-power bound to the original denominator mass,
given the exact identification of the rescaled profile's integrated p-th
power with its Banach/Lp norm power. -/
theorem denominator_mass_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℕ → E) (F : ℝ → ℝ) {p C q : ℝ}
    (hp : 1 ≤ p) (hC : 0 ≤ C) (hq : 1 ≤ q) (hf : ∀ k, ‖f k‖ ≤ C)
    (hbridge : powerMass p (fun x => q^2*F (q⁻¹*x)) = ‖scaledProfile q f‖^p) :
    |q^(2*p+1)*powerMass p F-‖leadProfile f‖^p| ≤
      p*((2*Real.pi/9)*C)^(p-1)*((Real.pi^3/(270*q^2))*C) := by
  rw [rescaled_powerMass p (by linarith) F] at hbridge
  rw [hbridge]
  exact profile_power_error f hp hC hq hf

#print axioms weighted_profile_norm
#print axioms scaledCoeff_summable_bound
#print axioms deltaCoeff_summable_bound
#print axioms profile_error
#print axioms real_rpow_difference_le
#print axioms profile_power_error
#print axioms denominator_mass_error

#print axioms scaledCoeff_delta_bound
#print axioms scaledCoeff_le_four_thirds
#print axioms leadCoeff_hasSum
#print axioms rescaled_powerMass
end SineGeneralP
