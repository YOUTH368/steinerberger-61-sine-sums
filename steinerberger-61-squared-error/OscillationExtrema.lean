/- SPDX-License-Identifier: MIT -/
import Oscillation
import Mathlib.Topology.Order.LiminfLimsup
set_option warningAsError true
open Filter Topology
namespace SineSquareOscillation

theorem centeredFraction_range (n h : ℕ) (hh : 0 < h) :
    -(1/2:ℝ) ≤ centeredFraction n h ∧
    centeredFraction n h ≤ 1/2-1/(h:ℝ) := by
  rw [centeredFraction_eq_mod n h hh]
  have h0 : (0:ℝ) < h := by exact_mod_cast hh
  have hr := Nat.mod_lt n hh
  have hr' : ((n%h:ℕ):ℝ) ≤ (h:ℝ)-1 := by
    have hn : n%h + 1 ≤ h := by omega
    have hnR : ((n%h:ℕ):ℝ)+1 ≤ (h:ℝ) := by exact_mod_cast hn
    linarith
  have hl : 0 ≤ ((n%h:ℕ):ℝ)/(h:ℝ) := by positivity
  have hu : ((n%h:ℕ):ℝ)/(h:ℝ) ≤ ((h:ℝ)-1)/(h:ℝ) :=
    div_le_div_of_nonneg_right hr' h0.le
  have he : ((h:ℝ)-1)/(h:ℝ) = 1 - 1/(h:ℝ) := by
    field_simp
  rw [he] at hu
  exact ⟨by linarith,by linarith⟩

theorem centeredFraction_factorial_sub_one (k h : ℕ) (hh : 0 < h) (hk : h ≤ k) :
    centeredFraction (k.factorial-1) h = 1/2-1/(h:ℝ) := by
  rw [centeredFraction_eq_mod _ _ hh]
  have hk0 := Nat.factorial_pos k
  have hEq : k.factorial-1+1=k.factorial := by omega
  have h0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial hh hk)
  have hm := Nat.add_mod (k.factorial-1) 1 h
  rw [hEq,h0] at hm
  have hr : (k.factorial-1)%h < h := Nat.mod_lt _ hh
  have hm' : (k.factorial-1)%h = h-1 := by
    by_cases h1 : h=1
    · subst h
      exact Nat.mod_one _
    · have hmod1 : 1%h = 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod1] at hm
      by_contra hne
      have hlt : (k.factorial-1)%h+1 < h := by omega
      rw [Nat.mod_eq_of_lt hlt] at hm
      omega
  rw [hm']
  have hr0 : (h:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hh)
  rw [Nat.cast_sub (by omega : 1 ≤ h)]
  push_cast
  field_simp
  ring

noncomputable def upperLimit {ι : Type*} (w : ι → ℝ) (h : ι → ℕ) : ℝ :=
  ∑' z, w z * (1/2 - 1/(h z:ℝ))

theorem coefficient_factorial_sub_one_limit {ι : Type*} (w : ι → ℝ) (h : ι → ℕ)
    (hw : Summable w) (hw0 : ∀ z, 0 ≤ w z) (hh : ∀ z, 0 < h z) :
    Tendsto (fun k : ℕ => coefficient w h (k.factorial-1)) atTop
      (𝓝 (upperLimit w h)) := by
  unfold coefficient upperLimit
  apply tendsto_tsum_of_dominated_convergence (bound := fun z => w z * (1/2)) (hw.mul_right _)
  · intro z
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop (h z)] with k hk
    rw [centeredFraction_factorial_sub_one k (h z) (hh z) hk]
  · exact Eventually.of_forall fun n z => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 z)]
      exact mul_le_mul_of_nonneg_left (abs_centeredFraction_le _ _ (hh z)) (hw0 z)

theorem coefficient_exact_bounds {ι : Type*} (w : ι → ℝ) (h : ι → ℕ)
    (hw : Summable w) (hw0 : ∀ z, 0 ≤ w z) (hh : ∀ z, 0 < h z) (n : ℕ) :
    lowerLimit w ≤ coefficient w h n ∧ coefficient w h n ≤ upperLimit w h := by
  have hdom (i : ι) : ‖w i * centeredFraction n (h i)‖ ≤ w i * (1/2) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 i)]
    exact mul_le_mul_of_nonneg_left (abs_centeredFraction_le _ _ (hh i)) (hw0 i)
  have hdomU (i : ι) : ‖w i * (1/2 - 1/(h i:ℝ))‖ ≤ w i * (1/2) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 i)]
    apply mul_le_mul_of_nonneg_left _ (hw0 i)
    have hhi : (1:ℝ) ≤ h i := by exact_mod_cast (hh i)
    have h1 : 1/(h i:ℝ) ≤ 1 := (div_le_one (by positivity)).2 hhi
    have h0 : 0 ≤ 1/(h i:ℝ) := by positivity
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  unfold lowerLimit coefficient upperLimit
  constructor
  · exact Summable.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left
      (centeredFraction_range n (h i) (hh i)).1 (hw0 i))
      (hw.mul_right _) ((hw.mul_right _).of_norm_bounded hdom)
  · exact Summable.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left
      (centeredFraction_range n (h i) (hh i)).2 (hw0 i))
      ((hw.mul_right _).of_norm_bounded hdom) ((hw.mul_right _).of_norm_bounded hdomU)

theorem factorial_sub_one_tendsto_atTop : Tendsto (fun k : ℕ => k.factorial-1) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [(tendsto_atTop.1 factorial_tendsto_atTop) (b+1)] with k hk
  omega

theorem coefficient_liminf_limsup {ι : Type*} (w : ι → ℝ) (h : ι → ℕ)
    (hw : Summable w) (hw0 : ∀ z, 0 ≤ w z) (hh : ∀ z, 0 < h z) :
    liminf (coefficient w h) atTop = lowerLimit w ∧
    limsup (coefficient w h) atTop = upperLimit w h := by
  have hL : ∀ᶠ n : ℕ in atTop, lowerLimit w ≤ coefficient w h n :=
    Eventually.of_forall fun n => (coefficient_exact_bounds w h hw hw0 hh n).1
  have hU : ∀ᶠ n : ℕ in atTop, coefficient w h n ≤ upperLimit w h :=
    Eventually.of_forall fun n => (coefficient_exact_bounds w h hw hw0 hh n).2
  have hBL : IsBoundedUnder (· ≥ ·) (atTop : Filter ℕ) (coefficient w h) :=
    ⟨lowerLimit w,hL⟩
  have hBU : IsBoundedUnder (· ≤ ·) (atTop : Filter ℕ) (coefficient w h) :=
    ⟨upperLimit w h,hU⟩
  constructor
  · apply le_antisymm _ (le_liminf_of_le hBU.isCoboundedUnder_ge hL)
    apply liminf_le_of_le hBL
    intro b hb
    exact ge_of_tendsto (coefficient_factorial_limit w h hw hw0 hh)
      (factorial_tendsto_atTop.eventually hb)
  · apply le_antisymm (limsup_le_of_le hBL.isCoboundedUnder_le hU) _
    apply le_limsup_of_le hBU
    intro b hb
    exact le_of_tendsto (coefficient_factorial_sub_one_limit w h hw hw0 hh)
      (factorial_sub_one_tendsto_atTop.eventually hb)

#print axioms coefficient_liminf_limsup
#print axioms centeredFraction_range
#print axioms centeredFraction_factorial_sub_one
#print axioms coefficient_factorial_sub_one_limit
#print axioms coefficient_exact_bounds
#print axioms factorial_sub_one_tendsto_atTop
end SineSquareOscillation
