/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticQ3Geometry
import NormalizedQuarticListSumBridge
set_option warningAsError true
namespace NormalizedQuarticBox
open Finset

def q3Vals : List (ℤ×ℤ×ℕ) :=
  q3intervals.map fun (a,b)=>(a,b,(b-a).natAbs*q3lower a b)

theorem q3points_length : q3points.length=79 := rfl

theorem q3Vals_length : q3Vals.length=78 := by
  simp [q3Vals,q3intervals,q3points_length]

/-- Generic lookup in the compressed grid, proved by zip/map/drop algebra;
no 78-way or pairwise numerical certificate replay is used. -/
theorem q3Vals_get (i : ℕ) (hi : i<78) : q3Vals[i]! =
    (q3Left i,q3Right i,(q3Right i-q3Left i).natAbs*q3lower (q3Left i) (q3Right i)) := by
  have hi₁ : i<q3points.length := by rw [q3points_length];omega
  have hi₂ : i+1<q3points.length := by rw [q3points_length];omega
  rw [getElem!_pos q3Vals i (q3Vals_length ▸ hi)]
  unfold q3Vals q3intervals q3Left q3Right
  rw [getElem!_pos q3points i hi₁,getElem!_pos q3points (i+1) hi₂]
  simp only [List.getElem_map,List.getElem_zip,List.getElem_drop]
  simp only [Nat.add_comm 1 i]

def q3GridSum (m : ℤ) : ℕ :=
  ∑ i∈Finset.range 78,∑ j∈Finset.range 78,
    q3lower (q3Left i) (q3Right i)*q3lower (q3Left j) (q3Right j)*
      q3lower (m-q3Right i-q3Right j) (m-q3Left i-q3Left j)*
      (q3Right i-q3Left i).natAbs*(q3Right j-q3Left j).natAbs

theorem q3GridSum_eq_box (m : ℤ) : q3GridSum m=q3box m := by
  symm
  have he : q3box m = q3Vals.foldl (fun s (a,b,A)=>s+q3Vals.foldl
      (fun t (c,d,B)=>t+A*B*q3lower (m-b-d) (m-a-c)) 0) 0 := rfl
  rw [he,foldl_list_eq_sum,zero_add,q3Vals_length]
  unfold q3GridSum
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.1 hi
  rw [q3Vals_get i hi']
  simp only [foldl_list_eq_sum,zero_add,q3Vals_length]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.1 hj
  rw [q3Vals_get j hj']
  simp only
  ac_rfl

theorem q3GridSum1_exact : q3GridSum 1=3044448898725302 :=
  (q3GridSum_eq_box 1).trans q3box1_exact
theorem q3GridSum2_exact : q3GridSum 2=3010423570946486 :=
  (q3GridSum_eq_box 2).trans q3box2_exact

#print axioms q3Vals_get
#print axioms q3GridSum1_exact
#print axioms q3GridSum2_exact
end NormalizedQuarticBox
