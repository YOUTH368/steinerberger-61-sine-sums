import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

open Filter Topology

namespace SineSquareOscillation

noncomputable def centeredFraction (n h : ℕ) : ℝ :=
  (n:ℝ)/(h:ℝ) - (⌊(n:ℝ)/(h:ℝ)⌋₊:ℝ) - 1/2

theorem centeredFraction_eq_mod (n h : ℕ) (hh : 0 < h) :
    centeredFraction n h = ((n % h : ℕ):ℝ)/(h:ℝ)-1/2 := by
  unfold centeredFraction
  rw [Nat.floor_div_eq_div]
  have h0 : (h:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hh)
  have q := Nat.mod_add_div n h
  have q' : ((n % h : ℕ):ℝ)+(h:ℝ)*((n / h : ℕ):ℝ) = (n:ℝ) := by exact_mod_cast q
  field_simp
  linarith

theorem abs_centeredFraction_le (n h : ℕ) (hh : 0 < h) :
    |centeredFraction n h| ≤ 1/2 := by
  rw [centeredFraction_eq_mod n h hh, abs_le]
  have h0 : (0:ℝ) < (h:ℝ) := by exact_mod_cast hh
  have hq : ((n % h : ℕ):ℝ) < (h:ℝ) := by exact_mod_cast Nat.mod_lt n hh
  have hq0 : 0 ≤ ((n % h : ℕ):ℝ)/(h:ℝ) := by positivity
  have hq1 : ((n % h : ℕ):ℝ)/(h:ℝ) ≤ 1 := (div_le_one h0).mpr hq.le
  constructor <;> linarith

theorem centeredFraction_factorial (k h : ℕ) (hh : 0 < h) (hk : h ≤ k) :
    centeredFraction k.factorial h = -(1/2) := by
  rw [centeredFraction_eq_mod _ _ hh, Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial hh hk)]
  simp

theorem centeredFraction_factorial_add_one (k h : ℕ) (hh : 0 < h) (hk : h ≤ k) :
    centeredFraction (k.factorial+1) h = centeredFraction 1 h := by
  rw [centeredFraction_eq_mod _ _ hh, centeredFraction_eq_mod _ _ hh]
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial hh hk)]
  simp

noncomputable def coefficient {ι : Type*} (w : ι → ℝ) (h : ι → ℕ) (n : ℕ) : ℝ :=
  ∑' z, w z * centeredFraction n (h z)

noncomputable def lowerLimit {ι : Type*} (w : ι → ℝ) : ℝ :=
  ∑' z, w z * (-(1/2))

noncomputable def upperSubLimit {ι : Type*} (w : ι → ℝ) (h : ι → ℕ) : ℝ :=
  ∑' z, w z * centeredFraction 1 (h z)

theorem coefficient_factorial_limit {ι : Type*} (w : ι → ℝ) (h : ι → ℕ)
    (hw : Summable w) (hw0 : ∀ z, 0 ≤ w z) (hh : ∀ z, 0 < h z) :
    Tendsto (fun k : ℕ => coefficient w h k.factorial) atTop (𝓝 (lowerLimit w)) := by
  unfold coefficient lowerLimit
  apply tendsto_tsum_of_dominated_convergence (bound := fun z => w z * (1/2)) (hw.mul_right _)
  · intro z
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop (h z)] with k hk
    rw [centeredFraction_factorial k (h z) (hh z) hk]
  · exact Eventually.of_forall fun n z => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 z)]
      exact mul_le_mul_of_nonneg_left (abs_centeredFraction_le _ _ (hh z)) (hw0 z)

theorem coefficient_factorial_add_one_limit {ι : Type*} (w : ι → ℝ) (h : ι → ℕ)
    (hw : Summable w) (hw0 : ∀ z, 0 ≤ w z) (hh : ∀ z, 0 < h z) :
    Tendsto (fun k : ℕ => coefficient w h (k.factorial+1)) atTop
      (𝓝 (upperSubLimit w h)) := by
  unfold coefficient upperSubLimit
  apply tendsto_tsum_of_dominated_convergence (bound := fun z => w z * (1/2)) (hw.mul_right _)
  · intro z
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop (h z)] with k hk
    rw [centeredFraction_factorial_add_one k (h z) (hh z) hk]
  · exact Eventually.of_forall fun n z => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 z)]
      exact mul_le_mul_of_nonneg_left (abs_centeredFraction_le _ _ (hh z)) (hw0 z)

theorem lowerLimit_lt_upperSubLimit {ι : Type*} (w : ι → ℝ) (h : ι → ℕ)
    (hw : Summable w) (hw0 : ∀ z, 0 ≤ w z) (hh : ∀ z, 0 < h z)
    (hex : ∃ z, 1 < h z ∧ 0 < w z) :
    lowerLimit w < upperSubLimit w h := by
  obtain ⟨z, hz, hwz⟩ := hex
  unfold lowerLimit upperSubLimit
  have hdom : ∀ i, ‖w i * centeredFraction 1 (h i)‖ ≤ w i * (1/2) := fun i => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 i)]
    exact mul_le_mul_of_nonneg_left (abs_centeredFraction_le _ _ (hh i)) (hw0 i)
  apply Summable.tsum_lt_tsum (i := z) _ _ (hw.mul_right _) ((hw.mul_right _).of_norm_bounded hdom)
  · intro i
    change w i * -(1/2) ≤ w i * centeredFraction 1 (h i)
    rw [centeredFraction_eq_mod _ _ (hh i)]
    apply mul_le_mul_of_nonneg_left _ (hw0 i)
    have : 0 ≤ ((1 % h i : ℕ):ℝ)/(h i:ℝ) := by positivity
    linarith
  · change w z * -(1/2) < w z * centeredFraction 1 (h z)
    rw [centeredFraction_eq_mod _ _ (hh z), Nat.mod_eq_of_lt hz]
    apply mul_lt_mul_of_pos_left _ hwz
    have : 0 < ((1:ℕ):ℝ)/(h z:ℝ) := by positivity
    linarith

theorem coefficient_no_limit {ι : Type*} (w : ι → ℝ) (h : ι → ℕ)
    (hw : Summable w) (hw0 : ∀ z, 0 ≤ w z) (hh : ∀ z, 0 < h z)
    (hex : ∃ z, 1 < h z ∧ 0 < w z) :
    ¬ ∃ L : ℝ, Tendsto (coefficient w h) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hA := hL.comp factorial_tendsto_atTop
  have hf : Tendsto (fun k : ℕ => k.factorial + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_succ _) factorial_tendsto_atTop
  have hB := hL.comp hf
  have h1 := tendsto_nhds_unique hA (coefficient_factorial_limit w h hw hw0 hh)
  have h2 := tendsto_nhds_unique hB (coefficient_factorial_add_one_limit w h hw hw0 hh)
  have hlt := lowerLimit_lt_upperSubLimit w h hw hw0 hh hex
  linarith

#print axioms coefficient_factorial_limit
#print axioms coefficient_factorial_add_one_limit
#print axioms lowerLimit_lt_upperSubLimit
#print axioms coefficient_no_limit

end SineSquareOscillation
