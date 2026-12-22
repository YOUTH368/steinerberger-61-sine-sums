/- SPDX-License-Identifier: MIT -/
import WeightedSquareTail
import ReciprocalMidpoint
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option warningAsError true
noncomputable section
namespace SineSquareTail

def rootWeight (j : ℕ) : ℝ := coeff j * Real.sqrt ((j:ℝ)+1)

private theorem coeff_nonneg' (j : ℕ) : 0 ≤ coeff j := by
  unfold coeff
  have hp := Real.pi_pos
  have hj := Nat.cast_nonneg (α := ℝ) j
  have hd : 0 < 4*((j:ℝ)+1)^2-1 := by nlinarith
  positivity

private theorem rootWeight_nonneg (j : ℕ) : 0 ≤ rootWeight j :=
  mul_nonneg (coeff_nonneg' j) (Real.sqrt_nonneg _)

theorem rootWeight_summable : Summable rootWeight := by
  have hs : Summable (fun j : ℕ => 1 / (j:ℝ) ^ (3/2:ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have ht := (summable_nat_add_iff 1).2 hs
  have hu : Summable (fun j : ℕ => 4/(3*Real.pi) * (1/((j:ℝ)+1)^(3/2:ℝ))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using ht.mul_left (4/(3*Real.pi))
  apply hu.of_nonneg_of_le rootWeight_nonneg
  intro j
  let x : ℝ := (j:ℝ)+1
  have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hx0 : 0 < x := by linarith
  have hp := Real.pi_pos
  have hd : 0 < 4*x^2-1 := by nlinarith
  have hpc : 0 < 3*Real.pi*x^2 := by positivity
  have hc : 4/(Real.pi*(4*x^2-1)) ≤ 4/(3*Real.pi*x^2) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have h : 3*x^2 ≤ 4*x^2-1 := by nlinarith
    nlinarith
  change 4/(Real.pi*(4*x^2-1))*Real.sqrt x ≤ _
  calc
    _ ≤ (4/(3*Real.pi*x^2))*Real.sqrt x :=
      mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg x)
    _ = 4/(3*Real.pi)*(1/x^(3/2:ℝ)) := by
      have hpow : x^2 = x^(3/2:ℝ)*x^(1/2:ℝ) := by
        rw [← Real.rpow_add hx0]
        rw [← Real.rpow_natCast x 2]
        congr 1
        norm_num
      rw [Real.sqrt_eq_rpow, hpow]
      have h1 : 0 < x^(1/2:ℝ) := Real.rpow_pos_of_pos hx0 _
      have h3 : 0 < x^(3/2:ℝ) := Real.rpow_pos_of_pos hx0 _
      field_simp

theorem coeff_min_summable :
    Summable (fun z : ℕ × ℕ => coeff z.1 * coeff z.2 * ((min (z.1+1) (z.2+1) : ℕ):ℝ)) := by
  have hp := rootWeight_summable.mul_of_nonneg rootWeight_summable
    rootWeight_nonneg rootWeight_nonneg
  apply hp.of_nonneg_of_le (fun z => mul_nonneg (mul_nonneg (coeff_nonneg' _) (coeff_nonneg' _)) (Nat.cast_nonneg _))
  intro z
  have hx : (0:ℝ) ≤ ((min (z.1+1) (z.2+1) : ℕ):ℝ) := Nat.cast_nonneg _
  have h1 : ((min (z.1+1) (z.2+1) : ℕ):ℝ) ≤ (z.1:ℝ)+1 := by
    exact_mod_cast min_le_left (z.1+1) (z.2+1)
  have h2 : ((min (z.1+1) (z.2+1) : ℕ):ℝ) ≤ (z.2:ℝ)+1 := by
    exact_mod_cast min_le_right (z.1+1) (z.2+1)
  have hm : ((min (z.1+1) (z.2+1) : ℕ):ℝ) ≤ Real.sqrt ((z.1:ℝ)+1) * Real.sqrt ((z.2:ℝ)+1) := by
    rw [← Real.mul_self_sqrt hx]
    exact mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  unfold rootWeight
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left hm (mul_nonneg (coeff_nonneg' _) (coeff_nonneg' _))

theorem weighted_min_error_bound (e : ℕ × ℕ → ℝ) {C : ℝ}
    (he : ∀ z, |e z| ≤ ((min (z.1+1) (z.2+1) : ℕ):ℝ) * C) :
    Summable (fun z => coeff z.1 * coeff z.2 * e z) ∧
    |∑' z, coeff z.1 * coeff z.2 * e z| ≤
      (∑' z : ℕ × ℕ, coeff z.1 * coeff z.2 * ((min (z.1+1) (z.2+1) : ℕ):ℝ)) * C := by
  have hs := coeff_min_summable.mul_right C
  have hnorm (z : ℕ × ℕ) : ‖coeff z.1 * coeff z.2 * e z‖ ≤
      (coeff z.1 * coeff z.2 * ((min (z.1+1) (z.2+1) : ℕ):ℝ)) * C := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (coeff_nonneg' _) (coeff_nonneg' _))]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (he z) (mul_nonneg (coeff_nonneg' _) (coeff_nonneg' _))
  have ht := hs.of_nonneg_of_le (fun z => norm_nonneg (coeff z.1 * coeff z.2 * e z)) hnorm
  refine ⟨Summable.of_norm ht, ?_⟩
  rw [← Real.norm_eq_abs, ← coeff_min_summable.tsum_mul_right]
  exact (norm_tsum_le_tsum_norm ht).trans (ht.tsum_le_tsum hnorm hs)

theorem second_kernel_error {n A B H : ℝ} (hn : 0 < n) (hA : 0 < A) (hB : 0 < B)
    (hH : 0 < H) (hprod : H^2 ≤ A*B) :
    |tail (⌊n/H⌋₊+1)/(2*A*B) -
       (H/(2*A*B*n) + H^2/(2*A*B*n^2)*(n/H-(⌊n/H⌋₊:ℝ)-1/2))|
       ≤ H * (9/(2*n^3)) := by
  have hp := real_cutoff_second_order (x := n/H) (div_pos hn hH)
  have hD : 0 < 2*A*B := by positivity
  have he : tail (⌊n/H⌋₊+1)/(2*A*B) -
       (H/(2*A*B*n) + H^2/(2*A*B*n^2)*(n/H-(⌊n/H⌋₊:ℝ)-1/2)) =
      (tail (⌊n/H⌋₊+1) - (1/(n/H)+(n/H-(⌊n/H⌋₊:ℝ)-1/2)/(n/H)^2))/(2*A*B) := by
    field_simp [hn.ne', hA.ne', hB.ne', hH.ne']
  rw [he, abs_div, abs_of_pos hD]
  calc
    _ ≤ (9/(n/H)^3)/(2*A*B) := div_le_div_of_nonneg_right hp hD.le
    _ = (H^2/(A*B)) * (H * (9/(2*n^3))) := by
      field_simp [hn.ne', hA.ne', hB.ne', hH.ne']
    _ ≤ 1 * (H * (9/(2*n^3))) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (div_le_one (mul_pos hA hB)).mpr hprod
    _ = _ := one_mul _

theorem weighted_second_kernel_error {n : ℝ} (hn : 0 < n)
    (A B H : ℕ × ℕ → ℝ) (hA : ∀ z, 0 < A z) (hB : ∀ z, 0 < B z)
    (hH : ∀ z, 0 < H z) (hprod : ∀ z, H z^2 ≤ A z*B z)
    (hmin : ∀ z, H z ≤ ((min (z.1+1) (z.2+1) : ℕ):ℝ)) :
    let e z := tail (⌊n/H z⌋₊+1)/(2*A z*B z) -
       (H z/(2*A z*B z*n) + H z^2/(2*A z*B z*n^2)*(n/H z-(⌊n/H z⌋₊:ℝ)-1/2))
    Summable (fun z => coeff z.1 * coeff z.2 * e z) ∧
    |∑' z, coeff z.1 * coeff z.2 * e z| ≤
      (∑' z : ℕ × ℕ, coeff z.1 * coeff z.2 * ((min (z.1+1) (z.2+1) : ℕ):ℝ)) * (9/(2*n^3)) := by
  dsimp
  apply weighted_min_error_bound
  intro z
  exact (second_kernel_error hn (hA z) (hB z) (hH z) (hprod z)).trans
    (mul_le_mul_of_nonneg_right (hmin z) (by positivity))

#print axioms rootWeight_summable
#print axioms coeff_min_summable
#print axioms weighted_min_error_bound
#print axioms second_kernel_error
#print axioms weighted_second_kernel_error
end SineSquareTail
