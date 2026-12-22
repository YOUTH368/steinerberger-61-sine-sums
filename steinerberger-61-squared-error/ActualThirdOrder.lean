/- SPDX-License-Identifier: MIT -/
import ActualOscillation
import ReciprocalThird
set_option warningAsError true
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace SineSquareTail
open Stein61 Stein61Fourier Stein61Global Stein61Rate SineSquareOscillation

def cutoffFrac (x : ℝ) : ℝ := x-(⌊x⌋₊:ℝ)-1/2

def thirdScalarError (x : ℝ) : ℝ :=
  tail (⌊x⌋₊+1) - (1/x + cutoffFrac x/x^2 + (cutoffFrac x^2-1/12)/x^3)

def thirdOscillation (n : ℕ) : ℝ :=
  ∑' z : ℕ×ℕ, correctionWeight z * (reducedH z:ℝ) *
    (centeredFraction n (reducedH z)^2-1/12)

def actualThirdResidual (n : ℕ) : ℝ :=
  (n:ℝ)^3*((∫ x in (0:ℝ)..1,(centeredSine n x-rateLimit x)^2) -
    (centeredSquareConstant/(n:ℝ) + centeredSquareOscillation n/(n:ℝ)^2)) - thirdOscillation n

private theorem third_posAB (z : ℕ×ℕ) : 0 < reducedA z ∧ 0 < reducedB z := by
  unfold reducedA reducedB
  have hg := Nat.gcd_pos_of_pos_left (z.2+1) (Nat.succ_pos z.1)
  exact ⟨Nat.div_pos (Nat.gcd_le_left _ (Nat.succ_pos _)) hg,
    Nat.div_pos (Nat.gcd_le_right _ (Nat.succ_pos _)) hg⟩

private theorem third_posH (z : ℕ×ℕ) : 0 < reducedH z :=
  lt_min (third_posAB z).1 (third_posAB z).2

private theorem third_coeff_nonneg (j : ℕ) : 0 ≤ coeff j := by
  unfold coeff
  have hj := Nat.cast_nonneg (α := ℝ) j
  have hp := Real.pi_pos
  have hd : 0 < 4*((j:ℝ)+1)^2-1 := by nlinarith
  positivity

private theorem third_prod (z : ℕ×ℕ) :
    (reducedH z:ℝ)^2 ≤ (reducedA z:ℝ)*(reducedB z:ℝ) := by
  have hha : (reducedH z:ℝ) ≤ reducedA z := by
    unfold reducedH
    exact_mod_cast min_le_left (reducedA z) (reducedB z)
  have hhb : (reducedH z:ℝ) ≤ reducedB z := by
    unfold reducedH
    exact_mod_cast min_le_right (reducedA z) (reducedB z)
  rw [pow_two]
  exact mul_le_mul hha hhb (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem third_hmin (z : ℕ×ℕ) :
    (reducedH z:ℝ) ≤ ((min (z.1+1) (z.2+1):ℕ):ℝ) := by
  unfold reducedH reducedA reducedB
  exact_mod_cast min_le_min (Nat.div_le_self _ _) (Nat.div_le_self _ _)

private theorem third_weight_bound (z : ℕ×ℕ) :
    0 ≤ correctionWeight z ∧ correctionWeight z ≤ coeff z.1 * coeff z.2/2 := by
  have ha : (0:ℝ) < reducedA z := by exact_mod_cast (third_posAB z).1
  have hb : (0:ℝ) < reducedB z := by exact_mod_cast (third_posAB z).2
  have hd : (reducedH z:ℝ)^2/(2*(reducedA z:ℝ)*(reducedB z:ℝ)) ≤ 1/2 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<2)).2
    nlinarith [third_prod z]
  unfold correctionWeight
  exact ⟨mul_nonneg (mul_nonneg (third_coeff_nonneg _) (third_coeff_nonneg _)) (by positivity),
    by simpa only [div_eq_mul_inv,one_mul] using
      mul_le_mul_of_nonneg_left hd (mul_nonneg (third_coeff_nonneg _) (third_coeff_nonneg _))⟩

private theorem bernoulli_bound (n : ℕ) (z : ℕ×ℕ) :
    |centeredFraction n (reducedH z)^2-1/12| ≤ 1/6 := by
  have h := abs_le.mp (abs_centeredFraction_le n _ (third_posH z))
  have hp := mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (centeredFraction n (reducedH z))]

private theorem third_weight_summable :
    Summable (fun z : ℕ×ℕ => correctionWeight z * (reducedH z:ℝ)) := by
  apply (coeff_min_summable.mul_right (1/2)).of_nonneg_of_le
  · intro z
    positivity [(third_weight_bound z).1]
  · intro z
    calc
      _ ≤ (coeff z.1*coeff z.2/2)*(reducedH z:ℝ) :=
        mul_le_mul_of_nonneg_right (third_weight_bound z).2 (Nat.cast_nonneg _)
      _ ≤ (coeff z.1*coeff z.2/2)*((min (z.1+1) (z.2+1):ℕ):ℝ) :=
        mul_le_mul_of_nonneg_left (third_hmin z) (by positivity [third_coeff_nonneg z.1,third_coeff_nonneg z.2])
      _ = _ := by ring

theorem third_oscillation_summable (n : ℕ) :
    Summable (fun z : ℕ×ℕ => correctionWeight z * (reducedH z:ℝ) *
      (centeredFraction n (reducedH z)^2-1/12)) := by
  apply (third_weight_summable.mul_right (1/6)).of_norm_bounded
  intro z
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg (third_weight_bound z).1 (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left (bernoulli_bound n z) (mul_nonneg (third_weight_bound z).1 (Nat.cast_nonneg _))

def thirdErrorTerm (n : ℕ) (z : ℕ×ℕ) : ℝ :=
  coeff z.1 * coeff z.2 * ((n:ℝ)^3/(2*(reducedA z:ℝ)*(reducedB z:ℝ))) *
    thirdScalarError ((n:ℝ)/(reducedH z:ℝ))

private theorem thirdTerm_eq (n : ℕ) (hn : 0 < n) (z : ℕ×ℕ) :
    thirdErrorTerm n z =
      (n:ℝ)^3 * (⟪centeredTermL2 n z.1, centeredTermL2 n z.2⟫_ℝ -
      (coeff z.1 * coeff z.2 * ((reducedH z:ℝ)/(2*(reducedA z:ℝ)*(reducedB z:ℝ)))/(n:ℝ) +
      correctionWeight z * centeredFraction n (reducedH z)/(n:ℝ)^2)) -
      correctionWeight z * (reducedH z:ℝ) * (centeredFraction n (reducedH z)^2-1/12) := by
  let A : ℝ := reducedA z
  let B : ℝ := reducedB z
  let H : ℝ := reducedH z
  have ha : 0 < A := by dsimp [A]; exact_mod_cast (third_posAB z).1
  have hb : 0 < B := by dsimp [B]; exact_mod_cast (third_posAB z).2
  have hh : 0 < H := by dsimp [H]; exact_mod_cast third_posH z
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hc (j : ℕ) : (4/Real.pi)*sineWeight j=coeff j := by
    unfold sineWeight coeff
    rw [div_mul_div_comm]
    norm_num
  have hi : ⟪centeredTermL2 n z.1, centeredTermL2 n z.2⟫_ℝ =
      coeff z.1*coeff z.2*(tail (⌊(n:ℝ)/H⌋₊+1)/(2*A*B)) := by
    unfold centeredTermL2
    rw [inner_smul_left,inner_smul_right,RCLike.conj_to_real,hc,hc,
      inner_cosineTail (Nat.succ_pos z.1) (Nat.succ_pos z.2)]
    have hfloor : ⌊(n:ℝ)/H⌋₊ = n / reducedH z := Nat.floor_div_eq_div n (reducedH z)
    rw [hfloor]
    dsimp only [A,B,reducedA,reducedB,reducedH]
    ring
  rw [hi]
  unfold thirdErrorTerm thirdScalarError cutoffFrac correctionWeight centeredFraction
  change coeff z.1*coeff z.2*((n:ℝ)^3/(2*A*B))*
    (tail (⌊(n:ℝ)/H⌋₊+1) -
      (1/((n:ℝ)/H)+((n:ℝ)/H-(⌊(n:ℝ)/H⌋₊:ℝ)-1/2)/((n:ℝ)/H)^2+
      (((n:ℝ)/H-(⌊(n:ℝ)/H⌋₊:ℝ)-1/2)^2-1/12)/((n:ℝ)/H)^3)) = _
  dsimp only [A,B,H] at ha hb hh ⊢
  field_simp [ha.ne',hb.ne',hh.ne',hnR.ne']
  ring

private theorem constant_summable :
    Summable (fun z : ℕ×ℕ => coeff z.1 * coeff z.2 *
      ((reducedH z:ℝ)/(2*(reducedA z:ℝ)*(reducedB z:ℝ)))) := by
  have hf := coeff_hasSum.summable.mul_of_nonneg coeff_hasSum.summable third_coeff_nonneg third_coeff_nonneg
  apply (hf.mul_right (1/2)).of_nonneg_of_le
  · intro z
    have ha : (0:ℝ) < reducedA z := by exact_mod_cast (third_posAB z).1
    have hb : (0:ℝ) < reducedB z := by exact_mod_cast (third_posAB z).2
    positivity [third_coeff_nonneg z.1,third_coeff_nonneg z.2]
  · intro z
    have ha : (0:ℝ) < reducedA z := by exact_mod_cast (third_posAB z).1
    have hb : (0:ℝ) < reducedB z := by exact_mod_cast (third_posAB z).2
    have hh : (1:ℝ) ≤ reducedH z := by exact_mod_cast third_posH z
    have hP := third_prod z
    have hq : (reducedH z:ℝ)/(2*(reducedA z:ℝ)*(reducedB z:ℝ)) ≤ 1/2 := by
      apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<2)).2
      nlinarith
    exact mul_le_mul_of_nonneg_left hq (mul_nonneg (third_coeff_nonneg _) (third_coeff_nonneg _))

private theorem firstOsc_summable (n : ℕ) :
    Summable (fun z : ℕ×ℕ => correctionWeight z * centeredFraction n (reducedH z)) := by
  apply (correctionWeight_summable.mul_right (1/2)).of_norm_bounded
  intro z
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (third_weight_bound z).1]
  exact mul_le_mul_of_nonneg_left (abs_centeredFraction_le n _ (third_posH z)) (third_weight_bound z).1

theorem actualThirdResidual_eq_tsum (n : ℕ) (hn : 0 < n) :
    actualThirdResidual n = ∑' z : ℕ×ℕ, thirdErrorTerm n z := by
  let m (z : ℕ×ℕ) := ⟪centeredTermL2 n z.1, centeredTermL2 n z.2⟫_ℝ
  let l (z : ℕ×ℕ) := coeff z.1*coeff z.2*((reducedH z:ℝ)/(2*(reducedA z:ℝ)*(reducedB z:ℝ)))
  let o (z : ℕ×ℕ) := correctionWeight z*centeredFraction n (reducedH z)
  let k (z : ℕ×ℕ) := correctionWeight z*(reducedH z:ℝ)*(centeredFraction n (reducedH z)^2-1/12)
  have hf := centeredTermL2_summable_norm n
  have hm : Summable m := by
    apply Summable.of_norm
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => norm_inner_le_norm _ _)
      (hf.mul_of_nonneg hf (fun _ => norm_nonneg _) fun _ => norm_nonneg _)
  have hl : Summable l := constant_summable
  have ho : Summable o := firstOsc_summable n
  have hk : Summable k := third_oscillation_summable n
  have he : (fun z : ℕ×ℕ => thirdErrorTerm n z) =
      fun z => (n:ℝ)^3*(m z-(l z/(n:ℝ)+o z/(n:ℝ)^2))-k z := funext (thirdTerm_eq n hn)
  unfold actualThirdResidual thirdOscillation
  rw [he, ((hm.sub ((hl.div_const _).add (ho.div_const _))).mul_left _).tsum_sub hk,
      (hm.sub ((hl.div_const _).add (ho.div_const _))).tsum_mul_left,
      hm.tsum_sub ((hl.div_const _).add (ho.div_const _)),
      (hl.div_const _).tsum_add (ho.div_const _),tsum_div_const,tsum_div_const]
  rw [centeredMoment_sq_eq_sum_inner n hn,actual_oscillation_eq n]
  rfl

#print axioms actualThirdResidual_eq_tsum
end SineSquareTail

namespace SineSquareTail
open SineSquareOscillation
private theorem thirdErrorTerm_global (n : ℕ) (hn : 0<n) (z : ℕ×ℕ) :
    ‖thirdErrorTerm n z‖ ≤ (correctionWeight z * (reducedH z:ℝ))*10 := by
  let A : ℝ := reducedA z
  let B : ℝ := reducedB z
  let H : ℝ := reducedH z
  have ha : 0 < A := by dsimp [A]; exact_mod_cast (third_posAB z).1
  have hb : 0 < B := by dsimp [B]; exact_mod_cast (third_posAB z).2
  have hh : 0 < H := by dsimp [H]; exact_mod_cast third_posH z
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hs : |thirdScalarError ((n:ℝ)/H)| ≤ 10/((n:ℝ)/H)^3 :=
    real_cutoff_third_order_global (div_pos hnR hh)
  have hp : 0 ≤ coeff z.1*coeff z.2*((n:ℝ)^3/(2*A*B)) := by
    positivity [third_coeff_nonneg z.1,third_coeff_nonneg z.2]
  rw [Real.norm_eq_abs]
  change |coeff z.1*coeff z.2*((n:ℝ)^3/(2*A*B))*thirdScalarError ((n:ℝ)/H)| ≤ _
  rw [abs_mul,abs_of_nonneg hp]
  calc
    _ ≤ coeff z.1*coeff z.2*((n:ℝ)^3/(2*A*B))*(10/((n:ℝ)/H)^3) :=
      mul_le_mul_of_nonneg_left hs hp
    _ = _ := by
      unfold correctionWeight
      dsimp [A,B,H] at ha hb hh ⊢
      field_simp [ha.ne',hb.ne',hh.ne',hnR.ne']

private theorem thirdErrorTerm_large (n : ℕ) (hn : 0<n) (z : ℕ×ℕ) (hz : reducedH z ≤ n) :
    ‖thirdErrorTerm n z‖ ≤
      (correctionWeight z*(reducedH z:ℝ)^2*7)/(n:ℝ) := by
  let A : ℝ := reducedA z
  let B : ℝ := reducedB z
  let H : ℝ := reducedH z
  have ha : 0 < A := by dsimp [A]; exact_mod_cast (third_posAB z).1
  have hb : 0 < B := by dsimp [B]; exact_mod_cast (third_posAB z).2
  have hh : 0 < H := by dsimp [H]; exact_mod_cast third_posH z
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hle : H ≤ (n:ℝ) := by dsimp [H]; exact_mod_cast hz
  have hf : 1 ≤ (n:ℝ)/H := (le_div_iff₀ hh).mpr (by simpa using hle)
  have hs : |thirdScalarError ((n:ℝ)/H)| ≤ 7/((n:ℝ)/H)^4 :=
    real_cutoff_third_order hf
  have hp : 0 ≤ coeff z.1*coeff z.2*((n:ℝ)^3/(2*A*B)) := by
    positivity [third_coeff_nonneg z.1,third_coeff_nonneg z.2]
  rw [Real.norm_eq_abs]
  change |coeff z.1*coeff z.2*((n:ℝ)^3/(2*A*B))*thirdScalarError ((n:ℝ)/H)| ≤ _
  rw [abs_mul,abs_of_nonneg hp]
  calc
    _ ≤ coeff z.1*coeff z.2*((n:ℝ)^3/(2*A*B))*(7/((n:ℝ)/H)^4) :=
      mul_le_mul_of_nonneg_left hs hp
    _ = _ := by
      unfold correctionWeight
      dsimp [A,B,H] at ha hb hh ⊢
      field_simp [ha.ne',hb.ne',hh.ne',hnR.ne']

/-- The actual squared error admits the full third-order oscillatory expansion.
The residual after subtraction of the three terms is o(n^-3). -/
theorem actualThirdResidual_tendsto_zero :
    Tendsto actualThirdResidual atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => ∑' z : ℕ×ℕ, thirdErrorTerm n z)
      atTop (𝓝 (∑' _ : ℕ×ℕ, (0:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence
      (bound := fun z => (correctionWeight z*(reducedH z:ℝ))*10) (third_weight_summable.mul_right _)
    · intro z
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hz := hi.const_mul (correctionWeight z*(reducedH z:ℝ)^2*7)
      simp only [mul_zero] at hz
      apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hz
      filter_upwards [eventually_gt_atTop (0:ℕ),eventually_ge_atTop (reducedH z)] with n hn hz
      simpa only [div_eq_mul_inv] using thirdErrorTerm_large n hn z hz
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      intro z
      exact thirdErrorTerm_global n hn z
  simp only [tsum_zero] at hlim
  apply Tendsto.congr' _ hlim
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (actualThirdResidual_eq_tsum n hn).symm

#print axioms third_oscillation_summable
#print axioms actualThirdResidual_tendsto_zero
end SineSquareTail
