/- SPDX-License-Identifier: MIT -/
import UniformCubeActual
import UniformCubeAnchors
import NormalizedQuarticActualBLower
set_option warningAsError true
set_option maxHeartbeats 300000
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace NormalizedQuarticGap
open SineResonance SineSquareTail Stein61Rate NormalizedQuarticBox

attribute [local irreducible] integerGridSum uniformFloor strongL
theorem strongJ2_cube_lower (m:ℕ) (hm:m=1∨m=3∨m=5∨m=7) :
    (462:ℝ)/1000 ≤ ∫y,fullResProfile 2 y^3*Real.cos (2*Real.pi*((m:ℝ)/2)*y) := by
  have hh := uniform_full_cubic_grid_lower 2 336 (Or.inl rfl)
    (Finset.range 672) (uniformLeft 336) (uniformRight 336) ((3*m:ℕ):ℤ)
    (by omega) (by rcases hm with rfl|rfl|rfl|rfl <;> decide)
    (fun i _=>uniform_width 336 i)
    (fun i hi=>by have h:=uniform_bound 336 i (Finset.mem_range.1 hi); omega)
    (fun i _ j _ hij=>uniform_order 336 i j hij)
  have he : ((3*m:ℕ):ℝ)/6=(m:ℝ)/2 := by push_cast; ring
  norm_num only [Int.cast_natCast] at hh
  rw [he] at hh
  apply le_trans _ hh
  rcases hm with rfl|rfl|rfl|rfl
  · have hx := uniformBox2_1
    norm_num at hx ⊢
    rw [hx]
    norm_num [den]
  · have hx := uniformBox2_3
    norm_num at hx ⊢
    rw [hx]
    norm_num [den]
  · have hx := uniformBox2_5
    norm_num at hx ⊢
    rw [hx]
    norm_num [den]
  · have hx := uniformBox2_7
    norm_num at hx ⊢
    rw [hx]
    norm_num [den]

theorem strongJ3_cube_lower (m:ℕ) (hm:m=1∨m=2∨m=4∨m=5) :
    (435:ℝ)/1000 ≤ ∫y,fullResProfile 3 y^3*Real.cos (2*Real.pi*((m:ℝ)/3)*y) := by
  have hh := uniform_full_cubic_grid_lower 3 312 (Or.inr rfl)
    (Finset.range 624) (uniformLeft 312) (uniformRight 312) ((2*m:ℕ):ℤ)
    (by omega) (by rcases hm with rfl|rfl|rfl|rfl <;> decide)
    (fun i _=>uniform_width 312 i)
    (fun i hi=>by have h:=uniform_bound 312 i (Finset.mem_range.1 hi); omega)
    (fun i _ j _ hij=>uniform_order 312 i j hij)
  have he : ((2*m:ℕ):ℝ)/6=(m:ℝ)/3 := by push_cast; ring
  norm_num only [Int.cast_natCast] at hh
  rw [he] at hh
  apply le_trans _ hh
  rcases hm with rfl|rfl|rfl|rfl
  · have hx := uniformBox3_1
    norm_num at hx ⊢
    rw [hx]
    norm_num [den]
  · have hx := uniformBox3_2
    norm_num at hx ⊢
    rw [hx]
    norm_num [den]
  · have hx := uniformBox3_4
    norm_num at hx ⊢
    rw [hx]
    norm_num [den]
  · have hx := uniformBox3_5
    norm_num at hx ⊢
    rw [hx]
    norm_num [den]

theorem qWeight_one_mode_lower (k:ℕ) :
    (14/11:ℝ)/(4*((k+1:ℕ):ℝ)^2-1)≤qWeight 1 k := by
  have h := qWeight_positive_label 1 (k+1) (by decide) (by omega)
  norm_num only [Nat.add_sub_cancel,Nat.cast_one,one_pow,mul_one] at h
  rw [h]
  have hk : (1:ℝ)≤((k+1:ℕ):ℝ) := by exact_mod_cast (show 1≤k+1 by omega)
  have hd : 0<4*((k+1:ℕ):ℝ)^2-1 := by nlinarith
  have hpi : (14/11:ℝ)≤4/Real.pi := by
    apply (le_div_iff₀ Real.pi_pos).2
    linarith [pi_lt22over7]
  calc
    _ ≤ (4/Real.pi)/(4*((k+1:ℕ):ℝ)^2-1) := div_le_div_of_nonneg_right hpi hd.le
    _ = _ := by field_simp

theorem B_lower_by_uniform_cubes (q:ℕ) (hq:0<q) (s:Finset ℕ)
    (W J:ℝ) (hW:0≤W) (hJ:0≤J) (hWq:W≤qWeightMass q)
    (hdiv:∀ k∈s,¬q∣k+1)
    (hC:∀k∈s,J≤∫y,fullResProfile q y^3*Real.cos
      (2*Real.pi*((((k+1):ℕ):ℝ)/(q:ℝ))*y)) :
    2*(W^3/(q:ℝ)*J)*(∑ k∈s, (14/11:ℝ)/(4*((k+1:ℕ):ℝ)^2-1))≤actualB q := by
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hpow : W^3≤(qWeightMass q)^3 := pow_le_pow_left₀ hW hWq 3
  have hWq0 := hW.trans hWq
  have hterm (k:ℕ) (hk:k∈s) :
      (W^3/(q:ℝ)*J)*((14/11:ℝ)/(4*((k+1:ℕ):ℝ)^2-1))≤actualBTerm q k := by
    unfold actualBTerm actualCubicCoefficient
    rw [if_neg (hdiv k hk),actualResProfile_cubic_cos_eq q (k+1) hq]
    have hp : W^3/(q:ℝ)*J≤(qWeightMass q)^3/(q:ℝ)*
        (∫ y,fullResProfile q y^3*Real.cos (2*Real.pi*((((k+1):ℕ):ℝ)/(q:ℝ))*y)) :=
      mul_le_mul (div_le_div_of_nonneg_right hpow hqR.le) (hC k hk) hJ (by positivity)
    rw [mul_comm _ ((14/11:ℝ)/(4*((k+1:ℕ):ℝ)^2-1))]
    exact mul_le_mul (qWeight_one_mode_lower k) hp (by positivity) (qWeight_nonneg 1 k (by decide))
  have hs := Finset.sum_le_sum hterm
  rw [←Finset.mul_sum] at hs
  have ht := (actualBTerm_summable q hq).sum_le_tsum s (fun k _=>(actualBTerm_bounds q k hq).1)
  unfold actualB
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hs.trans ht) (by norm_num : (0:ℝ)≤2)

theorem actualB_two_ultra_lower : (560:ℝ)/1000000≤actualB 2 := by
  have h := B_lower_by_uniform_cubes 2 (by decide) ({0,2,4,6}:Finset ℕ)
    (3/22) (462/1000) (by norm_num) (by norm_num) qWeightMass_two_lower
    (by intro k hk; simp only [Finset.mem_insert,Finset.mem_singleton] at hk; rcases hk with rfl|rfl|rfl|rfl <;> decide)
    (by intro k hk; apply strongJ2_cube_lower (k+1); simp only [Finset.mem_insert,Finset.mem_singleton] at hk;
        rcases hk with rfl|rfl|rfl|rfl <;> decide)
  norm_num [Finset.sum_insert,Finset.sum_singleton] at h
  linarith

theorem actualB_three_ultra_lower : (308:ℝ)/10000000≤actualB 3 := by
  have h := B_lower_by_uniform_cubes 3 (by decide) ({0,1,3,4}:Finset ℕ)
    (157/2700) (435/1000) (by norm_num) (by norm_num) qWeightMass_three_lower
    (by intro k hk; simp only [Finset.mem_insert,Finset.mem_singleton] at hk; rcases hk with rfl|rfl|rfl|rfl <;> decide)
    (by intro k hk; apply strongJ3_cube_lower (k+1); simp only [Finset.mem_insert,Finset.mem_singleton] at hk;
        rcases hk with rfl|rfl|rfl|rfl <;> decide)
  norm_num [Finset.sum_insert,Finset.sum_singleton] at h
  linarith

#print axioms actualB_two_ultra_lower
#print axioms actualB_three_ultra_lower
end NormalizedQuarticGap
