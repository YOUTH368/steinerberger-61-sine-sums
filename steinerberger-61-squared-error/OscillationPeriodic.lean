/- SPDX-License-Identifier: MIT -/
import ActualOscillation
import MinSum
set_option warningAsError true
noncomputable section
open Filter Topology
namespace SineSquareTail
open SineSquareOscillation

private theorem posCoeff (j : ℕ) : 0 ≤ coeff j := by
  unfold coeff
  have hj := Nat.cast_nonneg (α := ℝ) j
  have hp := Real.pi_pos
  have hd : 0 < 4*((j:ℝ)+1)^2-1 := by nlinarith
  positivity

private theorem posAB (z : ℕ×ℕ) : 0 < reducedA z ∧ 0 < reducedB z := by
  unfold reducedA reducedB
  have hg := Nat.gcd_pos_of_pos_left (z.2+1) (Nat.succ_pos z.1)
  exact ⟨Nat.div_pos (Nat.gcd_le_left _ (Nat.succ_pos _)) hg,
    Nat.div_pos (Nat.gcd_le_right _ (Nat.succ_pos _)) hg⟩

private theorem posH (z : ℕ×ℕ) : 0 < reducedH z := lt_min (posAB z).1 (posAB z).2

private theorem weight_bounds (z : ℕ×ℕ) :
    0 ≤ correctionWeight z ∧ correctionWeight z ≤ coeff z.1*coeff z.2/2 := by
  have ha : (0:ℝ) < reducedA z := by exact_mod_cast (posAB z).1
  have hb : (0:ℝ) < reducedB z := by exact_mod_cast (posAB z).2
  have hha : (reducedH z:ℝ) ≤ reducedA z := by
    unfold reducedH
    exact_mod_cast min_le_left (reducedA z) (reducedB z)
  have hhb : (reducedH z:ℝ) ≤ reducedB z := by
    unfold reducedH
    exact_mod_cast min_le_right (reducedA z) (reducedB z)
  have hprod : (reducedH z:ℝ)^2 ≤ (reducedA z:ℝ)*(reducedB z:ℝ) := by
    rw [pow_two]
    exact mul_le_mul hha hhb (Nat.cast_nonneg _) ha.le
  have hdiv : (reducedH z:ℝ)^2/(2*(reducedA z:ℝ)*(reducedB z:ℝ)) ≤ 1/2 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 2)).2
    nlinarith
  unfold correctionWeight
  constructor
  · exact mul_nonneg (mul_nonneg (posCoeff _) (posCoeff _)) (by positivity)
  · simpa only [div_eq_mul_inv, one_mul] using
      mul_le_mul_of_nonneg_left hdiv (mul_nonneg (posCoeff _) (posCoeff _))

private theorem idxH (z : ℕ×ℕ) :
    reducedH z ≤ z.1+1 ∧ reducedH z ≤ z.2+1 := by
  unfold reducedH reducedA reducedB
  exact ⟨(min_le_left _ _).trans (Nat.div_le_self _ _),
    (min_le_right _ _).trans (Nat.div_le_self _ _)⟩

private def tailCoeff (R j : ℕ) : ℝ := if R ≤ j then coeff j else 0
private theorem tailCoeff_nonneg (R j : ℕ) : 0 ≤ tailCoeff R j := by
  unfold tailCoeff
  split_ifs <;> simp [posCoeff]

private theorem tailCoeff_hasSum (R : ℕ) : HasSum (tailCoeff R)
    (2/Real.pi*(1/(2*(R:ℝ)+1))) := by
  let e : ℕ ≃ {j : ℕ // R ≤ j} :=
    { toFun := fun j => ⟨j+R,Nat.le_add_left _ _⟩
      invFun := fun j => j.val-R
      left_inv := fun j => Nat.add_sub_cancel j R
      right_inv := fun j => Subtype.ext (Nat.sub_add_cancel j.property) }
  have hh := SineSquareMinSum.coeff_tail_hasSum R
  change HasSum (fun j : ℕ => coeff (j+R)) (2/Real.pi*(1/(2*(R:ℝ)+1))) at hh
  have hh' : HasSum (fun j : {j : ℕ // R ≤ j} => coeff j.val)
      (2/Real.pi*(1/(2*(R:ℝ)+1))) := (e.hasSum_iff).mp hh
  have he : tailCoeff R = (Set.Ici R).indicator coeff := by
    funext j
    simp [tailCoeff,Set.indicator]
  rw [he]
  have hs : Summable ((Set.Ici R).indicator coeff) :=
    (summable_subtype_iff_indicator (s := Set.Ici R)).mp hh'.summable
  apply hs.hasSum_iff.mpr
  rw [← tsum_subtype (Set.Ici R) coeff]
  exact hh'.tsum_eq

/-- Oscillation with only denominators at most R, a periodic approximation. -/
def truncatedOscillation (R n : ℕ) : ℝ :=
  ∑' z : ℕ×ℕ, if reducedH z ≤ R then
    correctionWeight z * centeredFraction n (reducedH z) else 0

theorem truncatedOscillation_periodic (R n : ℕ) :
    truncatedOscillation R (n+R.factorial) = truncatedOscillation R n := by
  unfold truncatedOscillation
  apply tsum_congr
  intro z
  split_ifs with hz
  · have hh := posH z
    have hdiv := Nat.dvd_factorial hh hz
    rw [centeredFraction_eq_mod _ _ hh,centeredFraction_eq_mod _ _ hh]
    have hm := Nat.add_mod n R.factorial (reducedH z)
    rw [Nat.mod_eq_zero_of_dvd hdiv,add_zero,Nat.mod_mod] at hm
    rw [hm]
  · rfl

theorem truncatedOscillation_uniform_error (R n : ℕ) :
    |centeredSquareOscillation n-truncatedOscillation R n| ≤
      1/(Real.pi^2*(2*(R:ℝ)+1)^2) := by
  let f (z : ℕ×ℕ) := correctionWeight z*centeredFraction n (reducedH z)
  let g (z : ℕ×ℕ) := if reducedH z ≤ R then f z else 0
  have hfNorm (z : ℕ×ℕ) : ‖f z‖ ≤ correctionWeight z*(1/2) := by
    unfold f
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_bounds z).1]
    exact mul_le_mul_of_nonneg_left (abs_centeredFraction_le _ _ (posH z)) (weight_bounds z).1
  have hf := (correctionWeight_summable.mul_right (1/2)).of_norm_bounded hfNorm
  have hg : Summable g := by
    apply (correctionWeight_summable.mul_right (1/2)).of_norm_bounded
    intro z
    dsimp [g]
    split_ifs
    · exact hfNorm z
    · simp [mul_nonneg (weight_bounds z).1]
  have hp := (tailCoeff_hasSum R).summable
  have hprod := hp.mul_of_nonneg hp (tailCoeff_nonneg R) (tailCoeff_nonneg R)
  have hmajor (z : ℕ×ℕ) : ‖ f z-g z‖ ≤ tailCoeff R z.1*tailCoeff R z.2/4 := by
    by_cases hz : reducedH z ≤ R
    · simp only [g,if_pos hz,sub_self,norm_zero]
      positivity [tailCoeff_nonneg R z.1,tailCoeff_nonneg R z.2]
    · have h1 : R ≤ z.1 := by have := (idxH z).1; omega
      have h2 : R ≤ z.2 := by have := (idxH z).2; omega
      simp only [g,if_neg hz,sub_zero,tailCoeff,if_pos h1,if_pos h2]
      exact (hfNorm z).trans (by nlinarith only [(weight_bounds z).2])
  have hsum := (hprod.div_const 4).of_nonneg_of_le (fun _ => norm_nonneg _) hmajor
  have hd := hsum.tsum_le_tsum hmajor (hprod.div_const 4)
  have he' : |(∑' z,f z)-(∑' z,g z)| ≤ ∑' z : ℕ×ℕ, tailCoeff R z.1*tailCoeff R z.2/4 := by
    have he := norm_tsum_le_tsum_norm hsum
    rw [hf.tsum_sub hg,Real.norm_eq_abs] at he
    exact he.trans hd
  have hprodSum : (∑' z : ℕ×ℕ, tailCoeff R z.1*tailCoeff R z.2/4) =
      1/(Real.pi^2*(2*(R:ℝ)+1)^2) := by
    rw [tsum_div_const, ← hp.tsum_mul_tsum hp hprod,(tailCoeff_hasSum R).tsum_eq]
    field_simp
    ring
  rw [hprodSum] at he'
  rw [actual_oscillation_eq]
  exact he'

theorem truncatedOscillation_periodic_multiple (R n j : ℕ) :
    truncatedOscillation R (n+j*R.factorial) = truncatedOscillation R n := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,truncatedOscillation_periodic,ih]

/-- Every factorial period of the truncated sequence is a uniformly
quantified approximate period for the actual oscillating coefficient. -/
theorem actual_oscillation_factorial_shift (R n j : ℕ) :
    |centeredSquareOscillation (n+j*R.factorial)-centeredSquareOscillation n| ≤
      2/(Real.pi^2*(2*(R:ℝ)+1)^2) := by
  let m := n+j*R.factorial
  have h := truncatedOscillation_periodic_multiple R n j
  change truncatedOscillation R m = truncatedOscillation R n at h
  change |centeredSquareOscillation m-centeredSquareOscillation n| ≤ _
  have he : centeredSquareOscillation m-centeredSquareOscillation n =
      (centeredSquareOscillation m-truncatedOscillation R m)+
      (truncatedOscillation R n-centeredSquareOscillation n) := by
    rw [h]
    ring
  rw [he]
  calc
    _ ≤ |centeredSquareOscillation m-truncatedOscillation R m|+
        |truncatedOscillation R n-centeredSquareOscillation n| := abs_add_le _ _
    _ ≤ 1/(Real.pi^2*(2*(R:ℝ)+1)^2)+1/(Real.pi^2*(2*(R:ℝ)+1)^2) := by
      rw [abs_sub_comm (truncatedOscillation R n)]
      exact add_le_add (truncatedOscillation_uniform_error R m)
        (truncatedOscillation_uniform_error R n)
    _ = _ := by ring

#print axioms actual_oscillation_factorial_shift
#print axioms truncatedOscillation_periodic
#print axioms truncatedOscillation_uniform_error
end SineSquareTail
