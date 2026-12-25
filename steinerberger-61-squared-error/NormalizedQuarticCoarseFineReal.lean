/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticCoarsePointBound
import NormalizedQuarticCoarseFineRounding
import NormalizedQuarticCoarseFineMeshBridge
import NormalizedQuarticOriginLocalIntegral
set_option warningAsError true
noncomputable section
open MeasureTheory Set
namespace NormalizedQuarticGap

theorem coarsePoint_fine_eq_real (j i : ℕ) : actualMeshX j (16*i) = coarseFineMeshPoint j (8*i) := by
  unfold actualMeshX coarseFineMeshPoint coarseFineMeshScale
  push_cast; ring

theorem coarseFineMesh_mono_real (j a b : ℕ) (hab : a ≤ b) :
    coarseFineMeshPoint j a ≤ coarseFineMeshPoint j b := by
  unfold coarseFineMeshPoint
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (by unfold coarseFineMeshScale; positivity)
  exact_mod_cast Nat.add_le_add_left hab 128

/-- The scalar Lipschitz bounds give two affine envelopes on each coarse cell;
use their minimum on each fine cell. -/
def coarsePointRealOK (j i : ℕ) : Prop :=
    |originProfile (actualMeshX j (16*i))| ≤ (coarsePointCap j i:ℝ)/1000000

theorem coarsePointReal_of_integer (j i : ℕ) (h : coarsePointOK j i) : coarsePointRealOK j i :=
  coarsePoint_bound_real j i h

theorem coarseFine_actual_cell_real (j i : ℕ)
    (ha : coarsePointRealOK j (i/8)) (hb : coarsePointRealOK j (i/8+1))
    (x : ℝ) (hx : x ∈ Icc (coarseFineMeshPoint j i) (coarseFineMeshPoint j (i+1))) :
    |originProfile x| ≤ coarseFineMeshUpper j i := by
  let a := coarseFineMeshPoint j (8*(i/8))
  let b := coarseFineMeshPoint j (8*(i/8+1))
  let l := coarseFineMeshPoint j i
  let r := coarseFineMeshPoint j (i+1)
  have ha0 : 0 < a := coarseFineMeshPoint_pos j _
  have hi : 8*(i/8) ≤ i := by omega
  have hi' : i+1 ≤ 8*(i/8+1) := by omega
  have hal : a ≤ l := coarseFineMesh_mono_real j _ _ hi
  have hrb : r ≤ b := coarseFineMesh_mono_real j _ _ hi'
  have hlx : l ≤ x := hx.1
  have hxr : x ≤ r := hx.2
  have hax : a ≤ x := hal.trans hlx
  have hxb : x ≤ b := hxr.trans hrb
  have hx0 : 0 < x := ha0.trans_le hax
  have hA := ha
  have hB := hb
  unfold coarsePointRealOK at hA hB
  rw [coarsePoint_fine_eq_real] at hA hB
  change |originProfile a| ≤ _ at hA
  change |originProfile b| ≤ _ at hB
  have hleft : |originProfile x| ≤ (coarsePointCap j (i/8):ℝ)/1000000 + 2*(r-a)/a := by
    exact originProfile_abs_le_cell a r x _ ha0 ⟨hax,hxr⟩ hA
  have hright : |originProfile x| ≤ (coarsePointCap j (i/8+1):ℝ)/1000000 + 2*(b-l)/a := by
    have hdiff := originProfile_relative_difference_le x b hx0 hxb
    have hm : |originProfile x| ≤ |originProfile b|+|originProfile b-originProfile x| := by
      calc
        |originProfile x| = |originProfile b-(originProfile b-originProfile x)| := by congr 1; ring
        _ ≤ _ := by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (originProfile b) (-(originProfile b-originProfile x))
    have hle : 2*(b-x)/x ≤ 2*(b-l)/a := by
      calc
        _ ≤ 2*(b-x)/a := div_le_div_of_nonneg_left (by linarith) ha0 hax
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith) ha0.le
    linarith [hm, hdiff, hle, hB]
  have hm : ((i/8:ℕ):ℝ)*8 + (i%8:ℕ) = i := by
    exact_mod_cast (by omega : (i/8)*8+i%8=i)
  have hRat : 2*(r-a)/a = (2*((i%8:ℕ):ℝ)+2)/(coarseFineDen i:ℝ) := by
    unfold r a coarseFineMeshPoint coarseFineMeshScale coarseFineDen
    push_cast
    have h2 : (2:ℝ)^j ≠ 0 := by positivity
    have hd : (16:ℝ)+((i/8:ℕ):ℝ) ≠ 0 := by positivity
    rw [←hm]
    field_simp [h2,hd]
    ring
  have hRat' : 2*(b-l)/a = (2*(8-((i%8:ℕ):ℝ)))/(coarseFineDen i:ℝ) := by
    unfold b l a coarseFineMeshPoint coarseFineMeshScale coarseFineDen
    push_cast
    have h2 : (2:ℝ)^j ≠ 0 := by positivity
    have hd : (16:ℝ)+((i/8:ℕ):ℝ) ≠ 0 := by positivity
    rw [←hm]
    field_simp [h2,hd]
    ring
  rw [hRat] at hleft
  rw [hRat'] at hright
  have hd : 0 < (coarseFineDen i:ℝ) := by unfold coarseFineDen; positivity
  have heL : (coarsePointCap j (i/8):ℝ)/1000000 + (2*((i%8:ℕ):ℝ)+2)/(coarseFineDen i:ℝ) =
      (coarseFineLeft j i:ℝ)/((coarseFineDen i:ℝ)*1000000) := by
    unfold coarseFineLeft
    push_cast
    field_simp [hd]
  have heR : (coarsePointCap j (i/8+1):ℝ)/1000000 + 2*(8-((i%8:ℕ):ℝ))/(coarseFineDen i:ℝ) =
      (coarseFineRight j i:ℝ)/((coarseFineDen i:ℝ)*1000000) := by
    unfold coarseFineRight
    push_cast [Nat.cast_sub (Nat.mod_lt i (by decide : 0<8)).le]
    field_simp [hd]
  rw [heL] at hleft
  rw [heR] at hright
  have hmin : |originProfile x| ≤ ((min (coarseFineLeft j i) (coarseFineRight j i):ℕ):ℝ)/((coarseFineDen i:ℝ)*1000000) := by
    by_cases h : coarseFineLeft j i ≤ coarseFineRight j i
    · rw [min_eq_left h]; exact hleft
    · rw [min_eq_right (le_of_not_ge h)]; exact hright
  exact hmin.trans (coarseFineCap_ge j i)

/-- All point comparisons imply the middle integral cap; the fine cell
weights have been separately kernel-checked using only integer arithmetic. -/
theorem coarseFine_actual_middle_real (hc : ∀ j<16, ∀ i<17, coarsePointRealOK j i) :
    (∫ x in (1/4096:ℝ)..16,x*|originProfile x|^4) < 219/100 := by
  apply coarseFineMeshWhole_cap originProfile
  · intro j _
    apply originWeightedAbsFourth_intervalIntegrable
    · unfold coarseFineMeshScale; positivity
    · unfold coarseFineMeshScale
      rw [pow_succ]
      have h : (0:ℝ) ≤ 2^j := by positivity
      linarith
  · intro j _ i _
    exact originWeightedAbsFourth_intervalIntegrable _ _ (coarseFineMeshPoint_pos j i) (coarseFineMeshPoint_mono j i)
  · intro j hj i hi
    exact coarseFine_actual_cell_real j i (hc j hj (i/8) (by omega)) (hc j hj (i/8+1) (by omega))
#print axioms coarsePointReal_of_integer
#print axioms coarseFine_actual_cell_real
#print axioms coarseFine_actual_middle_real
end NormalizedQuarticGap
