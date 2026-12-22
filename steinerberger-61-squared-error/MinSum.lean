import Mathlib

open Filter Topology
open scoped ENNReal

namespace SineSquareMinSum

noncomputable def coeff (j : ℕ) : ℝ := 4/(Real.pi * (4*((j:ℝ)+1)^2-1))

private theorem coeff_pos (j : ℕ) : 0 < coeff j := by
  unfold coeff
  have hi : (0:ℝ) ≤ j := Nat.cast_nonneg _
  exact div_pos (by norm_num) (mul_pos Real.pi_pos (by nlinarith))

private noncomputable def tail (k : ℕ) : ℝ := 2/Real.pi * (1/(2*(k:ℝ)+1))

private theorem coeff_tel (j : ℕ) : coeff j = tail j-tail (j+1) := by
  unfold coeff tail
  push_cast
  have hp := Real.pi_pos
  have hj := Nat.cast_nonneg (α := ℝ) j
  have hq : 0 < 4*((j:ℝ)+1)^2-1 := by nlinarith
  have h1 : 0 < 2*(j:ℝ)+1 := by linarith
  have h2 : 0 < 2*((j:ℝ)+1)+1 := by linarith
  field_simp
  ring

private theorem tail_tendsto : Tendsto tail atTop (𝓝 0) := by
  have he : Tendsto (fun j : ℕ => 2*(j : ℝ)+1) atTop atTop := by
    apply tendsto_atTop_add_const_right
    exact Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  unfold tail
  simp only [one_div]
  simpa using (tendsto_inv_atTop_zero.comp he).const_mul (2/Real.pi)

theorem coeff_tail_hasSum (k : ℕ) : HasSum (fun j : ℕ => coeff (j+k)) (tail k) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun j => (coeff_pos (j+k)).le) _).2
  have hf : Tendsto (fun j : ℕ => tail (j+k)) atTop (𝓝 0) :=
    tail_tendsto.comp (tendsto_atTop_mono (fun j => Nat.le_add_right _ _) tendsto_id)
  have hs : Tendsto (fun j : ℕ => tail k-tail (j+k)) atTop (𝓝 (tail k-0)) := tendsto_const_nhds.sub hf
  have he (n : ℕ) : (∑ i ∈ Finset.range n, coeff (i+k)) = tail k-tail (n+k) := by
    let f : ℕ → ℝ := fun j => tail (j+k)
    have h (i : ℕ) : coeff (i+k) = f i-f (i+1) := by
      simp only [f, coeff_tel]
      rw [show i+k+1=i+1+k by omega]
    simp only [h, Finset.sum_range_sub', f, zero_add]
  simpa only [he, sub_zero] using hs

private noncomputable def A (j : ℕ) : ℝ≥0∞ := ENNReal.ofReal (coeff j)
private noncomputable def layer (k j : ℕ) : ℝ≥0∞ := if k ≤ j then A j else 0

private theorem layer_sum (k : ℕ) : ∑' j, layer k j = ENNReal.ofReal (tail k) := by
  let e : ℕ ≃ {j : ℕ // k ≤ j} :=
    { toFun := fun j => ⟨j+k,Nat.le_add_left _ _⟩
      invFun := fun j => j.val-k
      left_inv := fun j => Nat.add_sub_cancel j k
      right_inv := fun j => Subtype.ext (Nat.sub_add_cancel j.property) }
  calc
    _ = ∑' j : {j : ℕ // k ≤ j}, A j := by
      change _ = ∑' j : Set.Ici k, A j
      rw [tsum_subtype (Set.Ici k) A]
      apply tsum_congr
      intro j
      simp [layer, Set.indicator]
    _ = ∑' j : ℕ, A (j+k) := (e.tsum_eq (fun j => A j)).symm
    _ = _ := by
      unfold A
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => (coeff_pos (j+k)).le)
        (coeff_tail_hasSum k).summable, (coeff_tail_hasSum k).tsum_eq]

private theorem layer_pair_sum (p : ℕ × ℕ) :
    (∑' k, layer k p.1 * layer k p.2) = A p.1 * A p.2 * (min (p.1+1) (p.2+1) : ℕ) := by
  let s := Finset.range (min (p.1+1) (p.2+1))
  have he (k : ℕ) : layer k p.1 * layer k p.2 = (↑s : Set ℕ).indicator
      (fun _ => A p.1 * A p.2) k := by
    by_cases h1 : k ≤ p.1 <;> by_cases h2 : k ≤ p.2 <;>
      simp [layer, s, Set.indicator, h1, h2]
  calc
    _ = ∑' k, (↑s : Set ℕ).indicator (fun _ => A p.1 * A p.2) k := tsum_congr he
    _ = _ := by
      rw [← sum_eq_tsum_indicator _ s]
      simp [s, nsmul_eq_mul, mul_comm]

private theorem minsum_ennreal_identity :
    ∑' p : ℕ × ℕ, (A p.1 * A p.2) * (min (p.1+1) (p.2+1) : ℕ) =
    ∑' k : ℕ, (ENNReal.ofReal (tail k))^2 := by
  calc
    _ = ∑' p : ℕ × ℕ, ∑' k, layer k p.1 * layer k p.2 := by
      exact tsum_congr (fun p => (layer_pair_sum p).symm)
    _ = ∑' k, ∑' p : ℕ × ℕ, layer k p.1 * layer k p.2 := ENNReal.tsum_comm
    _ = _ := by
      apply tsum_congr
      intro k
      rw [ENNReal.tsum_prod', show (∑' a : ℕ, ∑' b : ℕ, layer k a * layer k b) =
        (∑' a, layer k a) * (∑' b, layer k b) by
          simp_rw [ENNReal.tsum_mul_left]
          rw [ENNReal.tsum_mul_right], layer_sum, pow_two]

theorem minsum_identity :
    ∑' p : ℕ × ℕ, coeff p.1 * coeff p.2 * ((min (p.1+1) (p.2+1) : ℕ):ℝ) =
    ∑' k : ℕ, (tail k)^2 := by
  have h := congrArg ENNReal.toReal minsum_ennreal_identity
  have hA (j : ℕ) : A j ≠ ⊤ := ENNReal.ofReal_ne_top
  have htail (k : ℕ) : 0 ≤ tail k := by unfold tail; positivity
  have h1 : ∀ p : ℕ × ℕ, A p.1 * A p.2 * (min (p.1+1) (p.2+1) : ℕ) ≠ ⊤ := by
    intro p
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (hA _) (hA _)) (ENNReal.natCast_ne_top _)
  have h2 : ∀ k : ℕ, (ENNReal.ofReal (tail k))^2 ≠ ⊤ :=
    fun _ => ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  rw [ENNReal.tsum_toReal_eq h1, ENNReal.tsum_toReal_eq h2] at h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, A, ENNReal.toReal_ofReal (coeff_pos _).le,
    ENNReal.toReal_ofReal (htail _), ENNReal.toReal_natCast] at h
  exact h

private theorem odd_basel :
    ∑' k : ℕ, 1/(2*(k:ℝ)+1)^2 = Real.pi^2/8 := by
  let f : ℕ → ℝ := fun n => 1/(n:ℝ)^2
  have hf : Summable f := hasSum_zeta_two.summable
  have he : Summable (fun k => f (2*k)) := hf.comp_injective (fun a b hab => by omega)
  have ho : Summable (fun k => f (2*k+1)) := hf.comp_injective (fun a b hab => by omega)
  have h := tsum_even_add_odd he ho
  have heq (k : ℕ) : f (2*k) = (1/4)*f k := by
    unfold f
    push_cast
    rw [mul_pow]
    ring
  have hoq (k : ℕ) : f (2*k+1) = 1/(2*(k:ℝ)+1)^2 := by
    simp [f]
  simp only [heq, hoq, hf.tsum_mul_left, show (∑' k, f k) = Real.pi^2/6 from hasSum_zeta_two.tsum_eq] at h
  linarith

theorem exact_minsum :
    ∑' p : ℕ × ℕ, coeff p.1 * coeff p.2 * ((min (p.1+1) (p.2+1) : ℕ):ℝ) = 1/2 := by
  rw [minsum_identity]
  have hs : Summable (fun k : ℕ => 1/(2*(k:ℝ)+1)^2) := by
    have h := hasSum_zeta_two.summable.comp_injective
      (show Function.Injective (fun k : ℕ => 2*k+1) from fun a b hab => by dsimp at hab; omega)
    simpa [Function.comp_def] using h
  have he (k : ℕ) : (tail k)^2 = (2/Real.pi)^2 * (1/(2*(k:ℝ)+1)^2) := by
    unfold tail
    rw [mul_pow, show (1/(2*(k:ℝ)+1))^2 = 1/(2*(k:ℝ)+1)^2 by rw [div_pow, one_pow]]
  simp only [he, hs.tsum_mul_left, odd_basel]
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  norm_num

theorem exact_remainder_constant :
    (9/2 : ℝ) * (∑' p : ℕ × ℕ, coeff p.1 * coeff p.2 *
      ((min (p.1+1) (p.2+1) : ℕ):ℝ)) = 9/4 := by
  rw [exact_minsum]
  norm_num

#print axioms coeff_tail_hasSum
#print axioms exact_minsum
#print axioms exact_remainder_constant

end SineSquareMinSum
