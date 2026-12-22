/- SPDX-License-Identifier: MIT -/
import ShiftedPairSum

namespace SineSquareTail

theorem shifted_pair_combined_error (m l n : ℕ) (hm : 0 < m) (hl : 0 < l)
    (hn : 0 < n) (h : ℤ) (hh : 2*|h| ≤ (n:ℤ)) :
    |(n:ℝ)*(∑' k : ℕ, ∑' j : ℕ,
       ((if ((m*(k+n+1):ℕ):ℤ)-((l*(j+n+1):ℕ):ℤ)=h then 1 else 0) +
        (if ((m*(k+n+1):ℕ):ℤ)-((l*(j+n+1):ℕ):ℤ)= -h then 1 else 0)) /
          (4*((k:ℝ)+n+1)*((j:ℝ)+n+1))) -
      (if (Int.gcd m l : ℤ) ∣ h then (Int.gcd m l : ℝ)/(2*max (m:ℝ) l) else 0)| ≤
      (4+3*|(h:ℝ)|)/(n:ℝ) := by
  let T := fun u : ℤ => shiftedPairTerm m l n u
  let A := fun u : ℤ => ∑' k : ℕ, ∑' j : ℕ, T u (k,j)
  let B : ℝ := if (Int.gcd m l : ℤ) ∣ h then (Int.gcd m l : ℝ)/max (m:ℝ) l else 0
  have hpos := shifted_pair_sum_error m l n hm hl hn h hh
  have hneg := shifted_pair_sum_error m l n hm hl hn (-h) (by simpa using hh)
  have hp : Summable (T h) := hpos.1
  have hq : Summable (T (-h)) := hneg.1
  have hrow (u : ℤ) (hu : Summable (T u)) (k : ℕ) :
      Summable (fun j => T u (k,j)) := hu.prod_factor k
  have h1 := hpos.2
  have h2 := hneg.2
  change |(n:ℝ)*A h-B| ≤ _ at h1
  simp only [Int.cast_neg,abs_neg,dvd_neg] at h2
  change |(n:ℝ)*A (-h)-B| ≤ _ at h2
  have heq (k j : ℕ) :
      (((if ((m*(k+n+1):ℕ):ℤ)-((l*(j+n+1):ℕ):ℤ)=h then 1 else 0) +
        (if ((m*(k+n+1):ℕ):ℤ)-((l*(j+n+1):ℕ):ℤ)= -h then 1 else 0)) : ℝ) /
          (4*((k:ℝ)+n+1)*((j:ℝ)+n+1)) = (T h (k,j)+T (-h) (k,j))/4 := by
    dsimp [T,shiftedPairTerm]
    have hk : 0 < (k:ℝ)+n+1 := by positivity
    have hj : 0 < (j:ℝ)+n+1 := by positivity
    split <;> split <;> field_simp <;> ring
  have hreindex : (∑' k : ℕ, ∑' j : ℕ, (T h (k,j)+T (-h) (k,j))/4) =
      (A h+A (-h))/4 := by
    have hsum : Summable (fun p => T h p + T (-h) p) := hp.add hq
    have hsum4 := hsum.div_const 4
    change (∑' k : ℕ, ∑' j : ℕ, _) = _
    rw [← hsum4.tsum_prod' (fun k => hsum4.prod_factor k),tsum_div_const,
      hp.tsum_add hq, hp.tsum_prod' (hrow h hp), hq.tsum_prod' (hrow (-h) hq)]
  simp_rw [heq]
  rw [hreindex]
  have hb : (if (Int.gcd m l : ℤ) ∣ h then (Int.gcd m l : ℝ)/(2*max (m:ℝ) l) else 0) = B/2 := by
    dsimp [B]
    split <;> ring
  rw [hb,show (n:ℝ)*((A h+A (-h))/4)-B/2 =
    ((n*A h-B)+(n*A (-h)-B))/4 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 4)).2
  calc
    _ ≤ |(n:ℝ)*A h-B| + |(n:ℝ)*A (-h)-B| := abs_add_le _ _
    _ ≤ (8+6*|(h:ℝ)|)/(n:ℝ) + (8+6*|(h:ℝ)|)/(n:ℝ) := add_le_add h1 h2
    _ = (4+3*|(h:ℝ)|)/(n:ℝ)*4 := by ring

#print axioms shifted_pair_combined_error
end SineSquareTail
