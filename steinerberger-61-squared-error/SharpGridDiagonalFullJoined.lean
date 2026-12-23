/- SPDX-License-Identifier: MIT -/
import SharpPairPointwise
import SharpPairGridAverage
import SharpPairTestsFullJoined
import SharpDiagonalLimitFullJoined
set_option warningAsError true
noncomputable section
namespace SineSharpLower
open Stein61 SineSquareTail

def gridGap (m : ℕ) (x : ℝ) : ℝ := circleGap ((m:ℝ)*x)/(m:ℝ)

/-- Min over the first M+1 rational grids. Starting at m=1 avoids an empty
minimum, and M=0 is the triangular-distance test. -/
def gridUnionGap : ℕ→ℝ→ℝ
  | 0, x => circleGap x
  | M+1, x => min (gridUnionGap M x) (gridGap (M+2) x)

theorem gridGap_nonneg (m : ℕ) (x : ℝ) : 0≤gridGap m x :=
  div_nonneg (circleGap_bounds _).1 (Nat.cast_nonneg _)

theorem gridGap_upper (m : ℕ) (x : ℝ) : gridGap m x≤1/(2*(m:ℝ)) := by
  unfold gridGap
  calc
    _ ≤ (1/2)/(m:ℝ) := div_le_div_of_nonneg_right (circleGap_bounds _).2 (Nat.cast_nonneg _)
    _ = _ := by ring

theorem gridGap_lip (m : ℕ) (hm : 0<m) (x y : ℝ) :
    gridGap m x≤|x-y|+gridGap m y := by
  have hmR : 0<(m:ℝ) := by positivity
  have hh := circleGap_le_abs_sub_add ((m:ℝ)*x) ((m:ℝ)*y)
  rw [← mul_sub,abs_mul,abs_of_pos hmR] at hh
  change circleGap ((m:ℝ)*x)/(m:ℝ)≤|x-y|+circleGap ((m:ℝ)*y)/(m:ℝ)
  calc
    _ ≤ ((m:ℝ)*|x-y|+circleGap ((m:ℝ)*y))/(m:ℝ) := div_le_div_of_nonneg_right hh hmR.le
    _ = _ := by field_simp

theorem gridGap_periodic (m : ℕ) : Function.Periodic (gridGap m) 1 := by
  intro x
  unfold gridGap
  rw [mul_add,mul_one]
  congr 1
  unfold circleGap
  rw [show (m:ℝ)*x+(m:ℝ)=(m:ℝ)*x+((m:ℤ):ℝ) by simp,Int.fract_add_intCast]

theorem gridUnionGap_nonneg (M : ℕ) (x : ℝ) : 0≤gridUnionGap M x := by
  induction M with
  | zero => exact (circleGap_bounds _).1
  | succ M ih => exact le_min ih (gridGap_nonneg _ _)

theorem gridUnionGap_le_gridGap (M m : ℕ) (hm : 0<m) (hmM : m≤M+1) (x : ℝ) :
    gridUnionGap M x≤gridGap m x := by
  induction M with
  | zero =>
    have he : m=1 := by omega
    subst m
    simp [gridUnionGap,gridGap]
  | succ M ih =>
    change min (gridUnionGap M x) (gridGap (M+2) x)≤_
    by_cases he : m=M+2
    · subst m
      exact min_le_right _ _
    · exact (min_le_left _ _).trans (ih (by omega))

theorem gridUnionGap_upper (M : ℕ) (x : ℝ) : gridUnionGap M x≤1/(2*((M:ℝ)+1)) := by
  simpa only [Nat.cast_succ] using
    (gridUnionGap_le_gridGap M (M+1) (by omega) (by omega) x).trans (gridGap_upper (M+1) x)

theorem gridUnionGap_lip_one (M : ℕ) (x y : ℝ) :
    gridUnionGap M x≤|x-y|+gridUnionGap M y := by
  induction M with
  | zero => exact circleGap_le_abs_sub_add x y
  | succ M ih =>
    change min (gridUnionGap M x) (gridGap (M+2) x)≤
      |x-y|+min (gridUnionGap M y) (gridGap (M+2) y)
    rw [add_min]
    exact le_min ((min_le_left _ _).trans ih)
      ((min_le_right _ _).trans (gridGap_lip (M+2) (by omega) x y))

theorem gridUnionGap_lip (M : ℕ) (x y : ℝ) :
    |gridUnionGap M x-gridUnionGap M y|≤|x-y| := by
  rw [abs_le]
  have h1 := gridUnionGap_lip_one M x y
  have h2 := gridUnionGap_lip_one M y x
  rw [abs_sub_comm y x] at h2
  exact ⟨by linarith,by linarith⟩

theorem gridUnionGap_periodic (M : ℕ) : Function.Periodic (gridUnionGap M) 1 := by
  induction M with
  | zero =>
    intro x
    unfold gridUnionGap circleGap
    rw [← Int.cast_one,Int.fract_add_intCast]
  | succ M ih =>
    intro x
    change min (gridUnionGap M (x+1)) (gridGap (M+2) (x+1)) =
      min (gridUnionGap M x) (gridGap (M+2) x)
    rw [ih x,gridGap_periodic _ x]

theorem gridGap_zero_at_fraction (m : ℕ) (hm : 0<m) (j : ℤ) :
    gridGap m ((j:ℝ)/(m:ℝ))=0 := by
  unfold gridGap
  rw [show (m:ℝ)*((j:ℝ)/(m:ℝ))=(j:ℝ) by field_simp]
  have hz : circleGap (j:ℝ)=0 := by
    unfold circleGap
    simp
  rw [hz,zero_div]

/-- Distinct fractions with denominators at most M+1 are separated by
at least 1/(M+1)^2, including fractions outside the unit interval. -/
theorem fraction_separation (M m l : ℕ) (hm : 0<m) (hl : 0<l)
    (hmM : m≤M+1) (hlM : l≤M+1) (j k : ℤ)
    (h : (j:ℝ)/(m:ℝ)≠(k:ℝ)/(l:ℝ)) :
    1/((M:ℝ)+1)^2≤|(j:ℝ)/(m:ℝ)-(k:ℝ)/(l:ℝ)| := by
  have hmR : 0<(m:ℝ) := by positivity
  have hlR : 0<(l:ℝ) := by positivity
  have he : (j:ℝ)/(m:ℝ)-(k:ℝ)/(l:ℝ)=((j*(l:ℤ)-k*(m:ℤ):ℤ):ℝ)/((m:ℝ)*l) := by
    push_cast
    field_simp
  have hi : j*(l:ℤ)-k*(m:ℤ)≠0 := by
    intro hz
    apply h
    rw [← sub_eq_zero,he,hz]
    simp
  have hi1 : (1:ℝ)≤|((j*(l:ℤ)-k*(m:ℤ):ℤ):ℝ)| := by
    have hh : 0 < |j*(l:ℤ)-k*(m:ℤ)| := abs_pos.mpr hi
    exact_mod_cast (show (1:ℤ)≤|j*(l:ℤ)-k*(m:ℤ)| by omega)
  have hM1 : (m:ℝ)≤(M:ℝ)+1 := by exact_mod_cast hmM
  have hM2 : (l:ℝ)≤(M:ℝ)+1 := by exact_mod_cast hlM
  rw [he,abs_div,abs_of_pos (mul_pos hmR hlR)]
  calc
    _ ≤ 1/((m:ℝ)*l) := one_div_le_one_div_of_le (by positivity)
      (by nlinarith [mul_le_mul hM1 hM2 hlR.le (show 0≤(M:ℝ)+1 by positivity)])
    _ ≤ _ := div_le_div_of_nonneg_right hi1 (by positivity)

theorem gridGap_eq_nearest (m : ℕ) (hm : 0<m) (x : ℝ) :
    ∃ j : ℤ, gridGap m x=|x-(j:ℝ)/(m:ℝ)| := by
  obtain ⟨j,hj⟩:=circleGap_nearest_int ((m:ℝ)*x)
  refine ⟨j,?_⟩
  rw [gridGap,hj,show |(m:ℝ)*x-(j:ℝ)|/(m:ℝ)=|((m:ℝ)*x-(j:ℝ))/(m:ℝ)| by
      rw [abs_div,abs_of_pos (show 0<(m:ℝ) by positivity)]]
  congr 1
  field_simp

theorem gridGap_local_lower (M m l : ℕ) (hm : 0<m) (hl : 0<l)
    (hmM : m≤M+1) (hlM : l≤M+1) (j : ℤ) (x : ℝ)
    (hx : |x-(j:ℝ)/(m:ℝ)|≤1/(2*((M:ℝ)+1)^2)) :
    |x-(j:ℝ)/(m:ℝ)|≤gridGap l x := by
  obtain ⟨k,hk⟩ := gridGap_eq_nearest l hl x
  rw [hk]
  by_cases h : (j:ℝ)/(m:ℝ)=(k:ℝ)/(l:ℝ)
  · rw [h]
  · have hs := fraction_separation M m l hm hl hmM hlM j k h
    have ht : |(j:ℝ)/(m:ℝ)-(k:ℝ)/(l:ℝ)| ≤
        |x-(j:ℝ)/(m:ℝ)|+|x-(k:ℝ)/(l:ℝ)| := by
      rw [abs_sub_comm x ((j:ℝ)/(m:ℝ))]
      exact abs_sub_le _ _ _
    have hf : 1/((M:ℝ)+1)^2 = 2*(1/(2*((M:ℝ)+1)^2)) := by field_simp
    rw [hf] at hs
    linarith

theorem gridUnionGap_lower_at_fraction (M m : ℕ) (hm : 0<m) (hmM : m≤M+1)
    (j : ℤ) (x : ℝ) (hx : |x-(j:ℝ)/(m:ℝ)|≤1/(2*((M:ℝ)+1)^2)) :
    |x-(j:ℝ)/(m:ℝ)|≤gridUnionGap M x := by
  have ha (l : ℕ) (hl : 0<l) (hlM : l≤M+1) :
      |x-(j:ℝ)/(m:ℝ)|≤gridGap l x := gridGap_local_lower M m l hm hl hmM hlM j x hx
  have haux (K : ℕ) (hK : K≤M) : |x-(j:ℝ)/(m:ℝ)|≤gridUnionGap K x := by
    induction K with
    | zero => simpa [gridUnionGap,gridGap] using ha 1 (by omega) (by omega)
    | succ K ih =>
      exact le_min (ih (by omega)) (ha (K+2) (by omega) (by omega))
  exact haux M le_rfl

theorem gridUnionGap_zero_at_fraction (M m : ℕ) (hm : 0<m) (hmM : m≤M+1) (j : ℤ) :
    gridUnionGap M ((j:ℝ)/(m:ℝ))=0 := by
  apply le_antisymm
  · exact (gridUnionGap_le_gridGap M m hm hmM _).trans_eq (gridGap_zero_at_fraction m hm j)
  · exact gridUnionGap_nonneg _ _

/-- Exact local cusp around any root of any included grid. -/
theorem gridUnionGap_local_exact (M m : ℕ) (hm : 0<m) (hmM : m≤M+1)
    (j : ℤ) (x : ℝ) (hx : |x-(j:ℝ)/(m:ℝ)|≤1/(2*((M:ℝ)+1)^2)) :
    gridUnionGap M x=|x-(j:ℝ)/(m:ℝ)| := by
  apply le_antisymm
  · have h := gridUnionGap_lip_one M x ((j:ℝ)/(m:ℝ))
    rwa [gridUnionGap_zero_at_fraction M m hm hmM j,add_zero] at h
  · exact gridUnionGap_lower_at_fraction M m hm hmM j x hx

#print axioms gridUnionGap_lip
#print axioms gridUnionGap_periodic
#print axioms gridUnionGap_upper
#print axioms gridUnionGap_local_exact
end SineSharpLower

namespace SineSharpLower
open Stein61 MeasureTheory

def gridTestNorm (M : ℕ) : ℝ := 1+1/(2*((M:ℝ)+1))
def normalizedGridTest (M : ℕ) (x : ℝ) : ℝ := gridUnionGap M x/gridTestNorm M

theorem gridTestNorm_pos (M : ℕ) : 0<gridTestNorm M := by unfold gridTestNorm; positivity

theorem normalizedGridTest_nonneg (M : ℕ) (x : ℝ) : 0≤normalizedGridTest M x :=
  div_nonneg (gridUnionGap_nonneg _ _) (gridTestNorm_pos _).le

theorem normalizedGridTest_abs_le (M : ℕ) (x : ℝ) :
    |normalizedGridTest M x|≤(1/(2*((M:ℝ)+1)))/gridTestNorm M := by
  rw [abs_of_nonneg (normalizedGridTest_nonneg _ _)]
  exact div_le_div_of_nonneg_right (gridUnionGap_upper _ _) (gridTestNorm_pos _).le

theorem normalizedGridTest_lip (M : ℕ) (x y : ℝ) :
    |normalizedGridTest M x-normalizedGridTest M y|≤(1/gridTestNorm M)*|x-y| := by
  unfold normalizedGridTest
  rw [← sub_div,abs_div,abs_of_pos (gridTestNorm_pos M)]
  refine (div_le_div_of_nonneg_right (gridUnionGap_lip _ _ _) (gridTestNorm_pos _).le).trans_eq ?_
  ring

theorem normalizedGridTest_BL_norm_budget (M : ℕ) :
    (1/(2*((M:ℝ)+1)))/gridTestNorm M+1/gridTestNorm M=1 := by
  rw [← add_div]
  unfold gridTestNorm
  rw [add_comm (1/(2*((M:ℝ)+1))) 1]
  apply div_self
  positivity

theorem normalizedGridTest_periodic (M : ℕ) : Function.Periodic (normalizedGridTest M) 1 := by
  intro x
  unfold normalizedGridTest
  rw [gridUnionGap_periodic M x]

theorem normalizedGridTest_measurable (M : ℕ) : Measurable (normalizedGridTest M) := by
  let K : NNReal := ⟨1/gridTestNorm M,by positivity [gridTestNorm_pos M]⟩
  have h : LipschitzWith K (normalizedGridTest M) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq]
    exact normalizedGridTest_lip M x y
  exact h.continuous.measurable

theorem normalizedGridTest_local_exact (M m : ℕ) (hm : 0<m) (hmM : m≤M+1)
    (j : ℤ) (x : ℝ) (hx : |x-(j:ℝ)/(m:ℝ)|≤1/(2*((M:ℝ)+1)^2)) :
    normalizedGridTest M x=|x-(j:ℝ)/(m:ℝ)|/gridTestNorm M := by
  unfold normalizedGridTest
  rw [gridUnionGap_local_exact M m hm hmM j x hx]

#print axioms normalizedGridTest_lip
#print axioms normalizedGridTest_BL_norm_budget
#print axioms normalizedGridTest_local_exact
end SineSharpLower

/- SPDX-License-Identifier: MIT -/
set_option warningAsError true
noncomputable section
open Finset Set
namespace SineSharpLower
open Stein61 SineSharpPair

def gridFoldTest (M m : ℕ) : ℝ→ℝ := reducedGridTest m (normalizedGridTest M)
def gridLocalWindow (M : ℕ) : ℝ := 1/(2*((M:ℝ)+1)^2)

theorem gridLocalWindow_pos (M : ℕ) : 0<gridLocalWindow M := by unfold gridLocalWindow; positivity

theorem gridLocalWindow_le_half (M : ℕ) : gridLocalWindow M≤1/2 := by
  unfold gridLocalWindow
  apply one_div_le_one_div_of_le (by norm_num)
  nlinarith [Nat.cast_nonneg (α:=ℝ) M]

theorem gridFoldTest_nonneg (M m : ℕ) (x : ℝ) : 0≤gridFoldTest M m x := by
  unfold gridFoldTest reducedGridTest
  exact div_nonneg (Finset.sum_nonneg fun j _=>normalizedGridTest_nonneg _ _) (Nat.cast_nonneg _)

theorem gridFoldTest_upper_gap (M m : ℕ) (hm : 0<m) (hmM : m≤M+1) (x : ℝ) :
    gridFoldTest M m x≤circleGap x/((m:ℝ)*gridTestNorm M) := by
  have hmR : 0<(m:ℝ) := by positivity
  have hM := gridTestNorm_pos M
  have he (j : ℕ) : gridGap m ((x+(j:ℝ))/(m:ℝ))=circleGap x/(m:ℝ) := by
    unfold gridGap
    rw [show (m:ℝ)*((x+(j:ℝ))/(m:ℝ))=x+(j:ℝ) by field_simp]
    congr 1
    unfold circleGap
    rw [← Int.cast_natCast j,Int.fract_add_intCast]
  unfold gridFoldTest reducedGridTest
  calc
    _ ≤ (∑ _j∈Finset.range m,circleGap x/((m:ℝ)*gridTestNorm M))/(m:ℝ) := by
      apply div_le_div_of_nonneg_right _ hmR.le
      apply Finset.sum_le_sum
      intro j hj
      unfold normalizedGridTest
      rw [← div_div]
      exact div_le_div_of_nonneg_right ((gridUnionGap_le_gridGap M m hm hmM _).trans_eq (he j)) hM.le
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; field_simp

theorem gridFoldTest_at_zero (M m : ℕ) (hm : 0<m) (hmM : m≤M+1) :
    gridFoldTest M m 0=0 := by
  apply le_antisymm _ (gridFoldTest_nonneg M m 0)
  have h := gridFoldTest_upper_gap M m hm hmM 0
  simpa [circleGap] using h

theorem gridFoldTest_local_left (M m : ℕ) (hm : 0<m) (hmM : m≤M+1) (x : ℝ)
    (hx : 0≤x) (hxM : x≤gridLocalWindow M) :
    gridFoldTest M m x=x/((m:ℝ)*gridTestNorm M) := by
  have hmR : (1:ℝ)≤m := by exact_mod_cast hm
  have hm0 : 0<(m:ℝ) := by linarith
  have hM := gridTestNorm_pos M
  have he (j : ℕ) : normalizedGridTest M ((x+(j:ℝ))/(m:ℝ))=x/((m:ℝ)*gridTestNorm M) := by
    have hdist : |(x+(j:ℝ))/(m:ℝ)-((j:ℤ):ℝ)/(m:ℝ)|=x/(m:ℝ) := by
      push_cast
      rw [← sub_div,show x+(j:ℝ)-(j:ℝ)=x by ring,abs_of_nonneg (div_nonneg hx hm0.le)]
    have hh : |(x+(j:ℝ))/(m:ℝ)-((j:ℤ):ℝ)/(m:ℝ)|≤1/(2*((M:ℝ)+1)^2) := by
      rw [hdist]
      exact (div_le_self hx hmR).trans hxM
    rw [normalizedGridTest_local_exact M m hm hmM j _ hh,hdist,div_div]
  unfold gridFoldTest reducedGridTest
  simp_rw [he]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  field_simp

theorem gridFoldTest_local_right (M m : ℕ) (hm : 0<m) (hmM : m≤M+1) (x : ℝ)
    (hx : x≤1) (hxM : 1-x≤gridLocalWindow M) :
    gridFoldTest M m x=(1-x)/((m:ℝ)*gridTestNorm M) := by
  have hmR : (1:ℝ)≤m := by exact_mod_cast hm
  have hm0 : 0<(m:ℝ) := by linarith
  have hM := gridTestNorm_pos M
  have he (j : ℕ) : normalizedGridTest M ((x+(j:ℝ))/(m:ℝ))=(1-x)/((m:ℝ)*gridTestNorm M) := by
    have hdist : |(x+(j:ℝ))/(m:ℝ)-((j+1:ℤ):ℝ)/(m:ℝ)|=(1-x)/(m:ℝ) := by
      push_cast
      rw [← sub_div,show x+(j:ℝ)-((j:ℝ)+1)=x-1 by ring,abs_div,abs_of_pos hm0,
        abs_of_nonpos (sub_nonpos.mpr hx),neg_sub]
    have hh : |(x+(j:ℝ))/(m:ℝ)-((j+1:ℤ):ℝ)/(m:ℝ)|≤1/(2*((M:ℝ)+1)^2) := by
      rw [hdist]
      exact (div_le_self (sub_nonneg.mpr hx) hmR).trans hxM
    rw [normalizedGridTest_local_exact M m hm hmM (j+1) _ hh,hdist,div_div]
  unfold gridFoldTest reducedGridTest
  simp_rw [he]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  field_simp

#print axioms gridFoldTest_upper_gap
#print axioms gridFoldTest_at_zero
#print axioms gridFoldTest_local_left
#print axioms gridFoldTest_local_right
end SineSharpLower

/- SPDX-License-Identifier: MIT -/
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set intervalIntegral
open scoped Topology
namespace SineSharpLower
open Stein61 Stein61Rate SineSquareTail SineSharpPair

theorem normalizedGridTest_bound_nonneg (M : ℕ) :
    0≤(1/(2*((M:ℝ)+1)))/gridTestNorm M := by
  have h := gridTestNorm_pos M
  positivity

theorem gridFoldTest_measurable (M m : ℕ) : Measurable (gridFoldTest M m) :=
  reducedGridTest_measurable m _ (normalizedGridTest_measurable M)

theorem gridFoldTest_abs_le (M m : ℕ) (hm : 0<m) (x : ℝ) :
    |gridFoldTest M m x|≤(1/(2*((M:ℝ)+1)))/gridTestNorm M :=
  reducedGridTest_abs_le m hm _ _ (normalizedGridTest_bound_nonneg M) (normalizedGridTest_abs_le M) x

theorem gridFold_weight_integrable (M m n : ℕ) (hm : 0<m) (hn : 2≤n) (a b : ℝ) :
    IntervalIntegrable (fun x=>gridFoldTest M m x*cosTailError n x^2) volume a b := by
  simpa [actualTailPair,pow_two] using
    actualTailPair_test_integrable n 1 1 hn (by norm_num) (by norm_num)
      (gridFoldTest M m) (gridFoldTest_measurable M m)
      ((1/(2*((M:ℝ)+1)))/gridTestNorm M) (gridFoldTest_abs_le M m hm) a b

/-- Exact finite-grid cusp test bracket for a single scalar diagonal. The
upper endpoint uses the full-circle triangular moment, the lower endpoint
uses two equal fixed windows. -/
theorem folded_diagonal_bracket (M m n : ℕ) (hm : 0<m) (hmM : m≤M+1) (hn : 2≤n) :
    (2/((m:ℝ)*gridTestNorm M))*(∫ x in (0:ℝ)..gridLocalWindow M,x*cosTailError n x^2)
        ≤ (∫ x in (0:ℝ)..1,gridFoldTest M m x*cosTailError n x^2) ∧
    (∫ x in (0:ℝ)..1,gridFoldTest M m x*cosTailError n x^2) ≤
        (1/((m:ℝ)*gridTestNorm M))*(∫ x in (0:ℝ)..1,circleGap x*cosTailError n x^2) := by
  let q := gridLocalWindow M
  let c := 1/((m:ℝ)*gridTestNorm M)
  let F := fun x : ℝ=>gridFoldTest M m x*cosTailError n x^2
  let E := fun x : ℝ=>x*cosTailError n x^2
  have hq : 0<q := gridLocalWindow_pos M
  have hq2 : q≤1/2 := gridLocalWindow_le_half M
  have hq1 : q≤1 := by linarith
  have hq' : q≤1-q := by linarith
  have h1q : 1-q≤1 := by linarith
  have hmR : 0<(m:ℝ) := by positivity
  have hM := gridTestNorm_pos M
  have hF (a b : ℝ) : IntervalIntegrable F volume a b := gridFold_weight_integrable M m n hm hn a b
  have hFn (x : ℝ) : 0≤F x := mul_nonneg (gridFoldTest_nonneg _ _ _) (sq_nonneg _)
  have hleft : (∫ x in (0:ℝ)..q,F x)=c*(∫ x in (0:ℝ)..q,E x) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hq.le]
    intro x hx
    dsimp [F,E,c]
    rw [gridFoldTest_local_left M m hm hmM x hx.1 hx.2]
    ring
  have hright : (∫ x in (1-q)..1,F x)=c*(∫ x in (0:ℝ)..q,E x) := by
    -- direct substitution theorem already gives the positive reflected interval
    have hR : (∫ x in (1-q)..1,F x)=∫ x in (0:ℝ)..q,F (1-x) := by
      simpa only [sub_zero] using (intervalIntegral.integral_comp_sub_left (a:=0) (b:=q) F 1).symm
    rw [hR,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hq.le]
    intro x hx
    dsimp [F,E,c]
    rw [gridFoldTest_local_right M m hm hmM (1-x) (by linarith [hx.1]) (by linarith [hx.2]),
      scalarSquare_reflect n x]
    ring
  have hsum := intervalIntegral.integral_add_adjacent_intervals (hF 0 q) (hF q (1-q))
  have hsum' := intervalIntegral.integral_add_adjacent_intervals (hF 0 (1-q)) (hF (1-q) 1)
  have hmid : 0≤(∫ x in q..(1-q),F x) := intervalIntegral.integral_nonneg hq' (fun x _=>hFn x)
  have hL : 2*c*(∫ x in (0:ℝ)..q,E x)≤(∫ x in (0:ℝ)..1,F x) := by
    linarith [hleft,hright,hsum,hsum']
  refine ⟨by simpa only [c,mul_one_div] using hL,?_⟩
  let K := fun x : ℝ=>min x (1-x)*cosTailError n x^2
  have hI := scalarSquare_integrable_unit n hn
  have hK : IntervalIntegrable K volume 0 1 := hI.continuousOn_mul (by
    fun_prop : ContinuousOn (fun x : ℝ=>min x (1-x)) (uIcc 0 1))
  have hEq : (∫ x in (0:ℝ)..1,K x)=∫ x in (0:ℝ)..1,circleGap x*cosTailError n x^2 := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le zero_le_one]
    intro x hx
    simp [K,circleGap_eq_min_unit x hx]
  rw [← hEq,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one (hF 0 1) (hK.const_mul _)
  intro x hx
  dsimp [F,K]
  rw [← circleGap_eq_min_unit x hx]
  have h := mul_le_mul_of_nonneg_right (gridFoldTest_upper_gap M m hm hmM x) (sq_nonneg (cosTailError n x))
  simpa only [c,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm,one_mul] using h

theorem folded_diagonal_limit (M m : ℕ) (hm : 0<m) (hmM : m≤M+1) :
    Tendsto (fun n : ℕ=>(n:ℝ)^2/Real.log (n:ℝ)*
      (∫ x in (0:ℝ)..1,gridFoldTest M m x*cosTailError n x^2)) atTop
        (𝓝 (1/(4*Real.pi^2*(m:ℝ)*gridTestNorm M))) := by
  let q := gridLocalWindow M
  let c := 1/((m:ℝ)*gridTestNorm M)
  let S := fun n : ℕ=>(n:ℝ)^2/Real.log (n:ℝ)
  have hq := gridLocalWindow_pos M
  have hq2 := gridLocalWindow_le_half M
  have hL := (diagonal_fixed_cutoff_limit q hq hq2).const_mul (2*c)
  have hU := diagonal_circle_limit.const_mul c
  have hL' : Tendsto (fun n : ℕ=>S n*((2*c)*(∫ x in (0:ℝ)..q,x*cosTailError n x^2))) atTop
      (𝓝 (1/(4*Real.pi^2*(m:ℝ)*gridTestNorm M))) := by
    convert hL using 1
    · funext n; dsimp [S]; ring
    · dsimp [c]; ring
  have hU' : Tendsto (fun n : ℕ=>S n*(c*(∫ x in (0:ℝ)..1,circleGap x*cosTailError n x^2))) atTop
      (𝓝 (1/(4*Real.pi^2*(m:ℝ)*gridTestNorm M))) := by
    convert hU using 1
    · funext n; dsimp [S]; ring
    · dsimp [c]; ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hL' hU'
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hnR : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
    have hS : 0≤S n := by dsimp [S]; positivity
    simpa only [c,mul_one_div] using mul_le_mul_of_nonneg_left (folded_diagonal_bracket M m n hm hmM hn).1 hS
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hnR : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
    have hS : 0≤S n := by dsimp [S]; positivity
    exact mul_le_mul_of_nonneg_left (folded_diagonal_bracket M m n hm hmM hn).2 hS

/-- Actual dilated diagonal limit for a single mode included in the finite
union. The rational-grid target vanishes for this mode. -/
theorem actual_grid_diagonal_limit (M m : ℕ) (hm : 0<m) (hmM : m≤M+1) :
    Tendsto (fun n : ℕ=>(n:ℝ)^2/Real.log (n:ℝ)*
      (∫ x in (0:ℝ)..1,normalizedGridTest M x*(cosTailError n ((m:ℝ)*x))^2)) atTop
        (𝓝 (1/(4*Real.pi^2*(m:ℝ)*gridTestNorm M))) := by
  apply (folded_diagonal_limit M m hm hmM).congr' _
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hK : Function.Periodic (fun x=>cosTailError n x^2) 1 := by
    simpa [actualTailPair,pow_two] using actualTailPair_periodic n 1 1
  have hI (a b : ℝ) : IntervalIntegrable (fun x=>normalizedGridTest M x*cosTailError n ((m:ℝ)*x)^2) volume a b := by
    simpa [actualTailPair,pow_two] using actualTailPair_test_integrable n m m hn hm hm
      (normalizedGridTest M) (normalizedGridTest_measurable M) _
      (normalizedGridTest_abs_le M) a b
  have hI' (j : ℕ) (_hj : j<m) : IntervalIntegrable
      (fun x=>normalizedGridTest M ((x+(j:ℝ))/(m:ℝ))*cosTailError n x^2) volume 0 1 := by
    simpa [actualTailPair,pow_two] using actualTailPair_test_integrable n 1 1 hn (by norm_num) (by norm_num)
      (fun x=>normalizedGridTest M ((x+(j:ℝ))/(m:ℝ))) ((normalizedGridTest_measurable M).comp (by fun_prop)) _
      (fun x=>normalizedGridTest_abs_le M _) 0 1
  have h := reducedGridTest_fold m hm (normalizedGridTest M) (fun x=>cosTailError n x^2) hK hI hI'
  exact congrArg (fun t : ℝ=>(n:ℝ)^2/Real.log (n:ℝ)*t) h.symm

#print axioms folded_diagonal_bracket
#print axioms folded_diagonal_limit
#print axioms actual_grid_diagonal_limit
end SineSharpLower
