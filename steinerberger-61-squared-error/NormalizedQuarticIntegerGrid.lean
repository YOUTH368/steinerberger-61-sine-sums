/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticBoxSum
import NormalizedQuarticFloorWeights
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
namespace NormalizedQuarticBox

def integerGridSum (s : Finset ℕ) (a b : ℕ→ℤ) (L : ℤ→ℤ→ℕ) (m : ℤ) : ℕ :=
  ∑ i∈s,∑ j∈s,L (a i) (b i)*L (a j) (b j)*
    L (m-b i-b j) (m-a i-a j)*(b i-a i).natAbs*(b j-a j).natAbs

theorem natAbs_sub_cast_of_le (a b : ℤ) (h : a≤b) :
    ((b-a).natAbs:ℝ)=(b:ℝ)-(a:ℝ) := by
  rw [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub,abs_of_nonneg]
  exact sub_nonneg.mpr (by exact_mod_cast h)

/-- Exact integer box sum lower bound, converting all integer floor heights
and nonuniform grid widths to the corresponding real convolution boxes. -/
theorem integerGrid_lower (s : Finset ℕ) (a b : ℕ→ℤ) (L : ℤ→ℤ→ℕ) (m : ℤ) (H : ℕ)
    (f : ℝ→ℝ) (hH : 0<H)
    (hG : Integrable (fun z : ℝ×ℝ=>f z.1*f z.2*f ((m:ℝ)/(H:ℝ)-z.1-z.2)))
    (hf0 : ∀x,0≤f x)
    (hab : ∀i∈s,a i≤b i)
    (horder : ∀i∈s,∀j∈s,i<j→b i≤a j)
    (hL : ∀i∈s,∀x∈Ioc ((a i:ℝ)/(H:ℝ)) ((b i:ℝ)/(H:ℝ)),
      (L (a i) (b i):ℝ)/(den:ℝ)≤f x)
    (hC : ∀i∈s,∀j∈s,∀x∈Icc (((m-b i-b j:ℤ):ℝ)/(H:ℝ)) (((m-a i-a j:ℤ):ℝ)/(H:ℝ)),
      (L (m-b i-b j) (m-a i-a j):ℝ)/(den:ℝ)≤f x) :
    (integerGridSum s a b L m:ℝ)/((den:ℝ)^3*(H:ℝ)^2) ≤
      ∫ z : ℝ×ℝ,f z.1*f z.2*f ((m:ℝ)/(H:ℝ)-z.1-z.2) := by
  have hHR : 0<(H:ℝ) := by exact_mod_cast hH
  have hD : 0<(den:ℝ) := by norm_num [den]
  let A i := (a i:ℝ)/(H:ℝ)
  let B i := (b i:ℝ)/(H:ℝ)
  let X i := (L (a i) (b i):ℝ)/(den:ℝ)
  let Y i j := (L (m-b i-b j) (m-a i-a j):ℝ)/(den:ℝ)
  have hAB (i : ℕ) (hi : i∈s) : A i≤B i :=
    div_le_div_of_nonneg_right (by exact_mod_cast hab i hi) hHR.le
  have hdisj : Set.Pairwise (↑s) (fun i j=>Disjoint (Ioc (A i) (B i)) (Ioc (A j) (B j))) := by
    intro i hi j hj hij
    rw [Set.disjoint_left]
    intro x hx hx'
    rcases lt_or_gt_of_ne hij with h|h
    · have he : B i≤A j := div_le_div_of_nonneg_right (by exact_mod_cast horder i hi j hj h) hHR.le
      linarith [hx.2,hx'.1]
    · have he : B j≤A i := div_le_div_of_nonneg_right (by exact_mod_cast horder j hj i hi h) hHR.le
      linarith [hx'.2,hx.1]
  have hh := tripleGrid_lower s A B X Y f ((m:ℝ)/(H:ℝ)) hG hf0 hAB hdisj
    (fun i _=>by unfold X;positivity) (fun i _ j _=>by unfold Y;positivity) hL ?_
  · have he : (integerGridSum s a b L m:ℝ)/((den:ℝ)^3*(H:ℝ)^2) =
        ∑ i∈s,∑ j∈s,X i*X j*Y i j*(B i-A i)*(B j-A j) := by
      unfold integerGridSum
      simp_rw [Nat.cast_sum,Nat.cast_mul,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [natAbs_sub_cast_of_le _ _ (hab i hi),natAbs_sub_cast_of_le _ _ (hab j hj)]
      unfold X Y A B
      field_simp
    rw [he]
    exact hh
  · intro i hi j hj x hx
    apply hC i hi j hj x
    unfold A B at hx
    simpa only [Int.cast_sub,sub_div] using hx

#print axioms integerGrid_lower
end NormalizedQuarticBox
