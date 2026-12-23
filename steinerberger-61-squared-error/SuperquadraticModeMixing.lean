/- SPDX-License-Identifier: MIT -/
import SuperquadraticGroupMixing
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Finset.Option
set_option warningAsError true
noncomputable section
open Finset
namespace SuperquadraticMixing

/-- Weighted Jensen with total weight at most one, by adding a zero atom. -/
theorem weighted_rpow_le {ι : Type*} (I : Finset ι) (w z : ι→ℝ) (q : ℝ)
    (hq : 1≤q) (hw : ∀ i∈I,0≤w i) (hm : ∑ i∈I,w i≤1)
    (hz : ∀ i∈I,0≤z i) :
    (∑ i∈I,w i*z i)^q≤∑ i∈I,w i*(z i)^q := by
  classical
  let J := insert none (I.map ⟨Option.some,Option.some_injective _⟩)
  let W : Option ι→ℝ := fun i => i.elim (1-(∑ j∈I,w j)) w
  let Z : Option ι→ℝ := fun i => i.elim 0 z
  have hn : none ∉ I.map ⟨Option.some,Option.some_injective _⟩ := by simp
  have hW : ∀ i∈J,0≤W i := by
    intro i hi
    cases i with
    | none => exact sub_nonneg.mpr hm
    | some i =>
      have hm' : i∈I := by simpa [J] using hi
      exact hw i hm'
  have hZ : ∀ i∈J,0≤Z i := by
    intro i hi
    cases i with
    | none => exact le_rfl
    | some i =>
      have hm' : i∈I := by simpa [J] using hi
      exact hz i hm'
  have hWsum : (∑ i∈J,W i)=1 := by
    simp [J, W, sum_insert hn, sum_map]
  have h := Real.rpow_arith_mean_le_arith_mean_rpow J W Z hW hWsum hZ hq
  simpa [J,W,Z,sum_insert hn,sum_map,Real.zero_rpow (by linarith : q≠0)] using h

/-- All finite mode assignments: superquadratic signed group mixing, with
one normalized positive coefficient weight per mode. -/
theorem superquadratic_mode_mixing {ι κ : Type*} [DecidableEq κ]
    (M : Finset ι) (root : ι→κ) (w v : ι→ℝ) (p : ℝ)
    (hp : 2<p) (hw : ∀ i∈M,0≤w i) (hm : ∑ i∈M,w i≤1) :
    let S := M.image root
    let U := fun r : κ => ∑ i∈M.filter (fun i => root i=r), w i*v i
    abs (|∑ i∈M,w i*v i|^p-(∑ r∈S,|U r|^p)) ≤
      (4+(p+1)*2^(p-1))*
      (∑ i∈M,∑ j∈M,if root i=root j then 0 else w i*w j*|v i|^(p-1)*|v j|) := by
  classical
  dsimp only
  let S := M.image root
  let F (r : κ) := M.filter (fun i => root i=r)
  let U (r : κ) := ∑ i∈F r,w i*v i
  let X (r : κ) := ∑ i∈F r,w i*|v i|
  let Y (r : κ) := ∑ i∈F r,w i*|v i|^(p-1)
  let T := ∑ r∈S,X r
  have hmap : ∀ i∈M, root i∈S := fun i hi => mem_image_of_mem root hi
  have hSub (r : κ) : F r⊆M := filter_subset _ _
  have hx (r : κ) (_ : r∈S) : |U r|≤X r := by
    change |∑ i∈F r,w i*v i|≤∑ i∈F r,w i*|v i|
    calc
      _ ≤ ∑ i∈F r,|w i*v i| := abs_sum_le_sum_abs _ _
      _ = _ := by
        apply sum_congr rfl
        intro i hi
        rw [abs_mul,abs_of_nonneg (hw i (hSub r hi))]
  have hY (r : κ) (_ : r∈S) : 0≤Y r :=
    sum_nonneg fun i hi => mul_nonneg (hw i (hSub r hi)) (Real.rpow_nonneg (abs_nonneg _) _)
  have hl (r : κ) (_ : r∈S) : (X r)^(p-1)≤Y r := by
    apply weighted_rpow_le (F r) w (fun i=>|v i|) (p-1) (by linarith)
      (fun i hi=>hw i (hSub r hi)) ?_ (fun i _=>abs_nonneg _)
    exact (sum_le_sum_of_subset_of_nonneg (hSub r) (fun i hi _=>hw i hi)).trans hm
  have hXs : (∑ r∈S,X r)=∑ i∈M,w i*|v i| := sum_fiberwise_of_maps_to hmap _
  have hYs : (∑ r∈S,Y r)=∑ i∈M,w i*|v i|^(p-1) := sum_fiberwise_of_maps_to hmap _
  have ht : (∑ r∈S,X r)^(p-1)≤∑ r∈S,Y r := by
    rw [hXs,hYs]
    exact weighted_rpow_le M w (fun i=>|v i|) _ (by linarith) hw hm (fun i _=>abs_nonneg _)
  have hvsum : (∑ r∈S,U r)=∑ i∈M,w i*v i := sum_fiberwise_of_maps_to hmap _
  let W (i j : ι) : ℝ := if root i=root j then 0 else w i*w j*|v i|^(p-1)*|v j|
  have hfiber (r s : κ) :
      (if r=s then 0 else Y r*X s) = ∑ i∈F r,∑ j∈F s,W i j := by
    by_cases h : r=s
    · simp only [if_pos h]
      symm
      apply sum_eq_zero
      intro i hi
      apply sum_eq_zero
      intro j hj
      have he : root i=root j := (mem_filter.mp hi).2.trans (h.trans (mem_filter.mp hj).2.symm)
      simp [W,he]
    · simp only [if_neg h]
      change (∑ i∈F r,w i*|v i|^(p-1))*(∑ j∈F s,w j*|v j|)=_
      rw [sum_mul]
      apply sum_congr rfl
      intro i hi
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      have he : root i≠root j := fun h' => h ((mem_filter.mp hi).2.symm.trans (h'.trans (mem_filter.mp hj).2))
      simp only [W,if_neg he]
      ring
  have hbudget : (∑ r∈S,Y r*(T-X r))=∑ i∈M,∑ j∈M,W i j := by
    calc
      _ = ∑ r∈S,∑ s∈S,if r=s then 0 else Y r*X s := by
        apply sum_congr rfl
        intro r hr
        have hsum : T-X r=∑ s∈S.erase r,X s := by
          have h := sum_erase_add S X hr
          unfold T
          linarith
        rw [hsum,mul_sum,←sum_erase_add S (fun s=>if r=s then (0:ℝ) else Y r*X s) hr]
        simp only [ite_true,add_zero]
        apply sum_congr rfl
        intro j hj
        simp [Ne.symm (ne_of_mem_erase hj)]
      _ = ∑ r∈S,∑ s∈S,∑ i∈F r,∑ j∈F s,W i j := by
        apply sum_congr rfl
        intro r _
        apply sum_congr rfl
        intro s _
        exact hfiber r s
      _ = ∑ r∈S,∑ i∈F r,∑ s∈S,∑ j∈F s,W i j := by
        apply sum_congr rfl
        intro r _
        rw [sum_comm]
      _ = ∑ r∈S,∑ i∈F r,∑ j∈M,W i j := by
        apply sum_congr rfl
        intro r _
        apply sum_congr rfl
        intro i _
        exact sum_fiberwise_of_maps_to hmap (W i)
      _ = _ := sum_fiberwise_of_maps_to hmap _
  have h := group_mixing S U X Y p hp hx hY hl ht
  dsimp only at h
  rw [hvsum,hbudget] at h
  exact h

#print axioms weighted_rpow_le
#print axioms superquadratic_mode_mixing
end SuperquadraticMixing
