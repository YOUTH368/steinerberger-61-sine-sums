/- SPDX-License-Identifier: MIT -/
import ActualOscillation
import MinSum
set_option warningAsError true
noncomputable section
open Filter Topology Finset
open scoped ENNReal
namespace SineSquareMinSum

def truncScale (n k : ℕ) : ℝ := (k:ℝ)*min 1 ((k:ℝ)/(n:ℝ))
def scaleIncrement (n k : ℕ) : ℝ := if k < n then (2*(k:ℝ)+1)/(n:ℝ) else 1
def harmonicPartial (n : ℕ) : ℝ := ∑ k ∈ range n, 1/((k:ℝ)+1)

private theorem truncScale_nonneg (n k : ℕ) : 0 ≤ truncScale n k := by
  unfold truncScale
  exact mul_nonneg (Nat.cast_nonneg _) (le_min (by norm_num) (by positivity))

private theorem scaleIncrement_nonneg (n k : ℕ) : 0 ≤ scaleIncrement n k := by
  unfold scaleIncrement
  split_ifs <;> positivity

theorem scaleIncrement_eq {n : ℕ} (hn : 0 < n) (k : ℕ) :
    scaleIncrement n k = truncScale n (k+1)-truncScale n k := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  unfold scaleIncrement truncScale
  split_ifs with hk
  · have hle : ((k:ℝ)+1) ≤ (n:ℝ) := by exact_mod_cast (show k+1 ≤ n by omega)
    have hle' : (k:ℝ) ≤ (n:ℝ) := by linarith
    have h1 := (div_le_one hnR).mpr hle
    have h2 := (div_le_one hnR).mpr hle'
    rw [Nat.cast_add,Nat.cast_one,min_eq_right h1,min_eq_right h2]
    ring
  · have hle : (n:ℝ) ≤ (k:ℝ) := by exact_mod_cast Nat.le_of_not_gt hk
    have h1 := (one_le_div hnR).mpr (show (n:ℝ) ≤ (k:ℝ)+1 by linarith)
    have h2 := (one_le_div hnR).mpr hle
    rw [Nat.cast_add,Nat.cast_one,min_eq_left h1,min_eq_left h2]
    ring

theorem truncScale_sum_increment {n : ℕ} (hn : 0 < n) (m : ℕ) :
    (∑ k ∈ range m, scaleIncrement n k) = truncScale n m := by
  induction m with
  | zero => simp [truncScale]
  | succ m ih =>
    rw [sum_range_succ,ih,scaleIncrement_eq hn]
    ring

private theorem coeff_nonneg (j : ℕ) : 0 ≤ coeff j := by
  unfold coeff
  have hj : (0:ℝ) ≤ j := Nat.cast_nonneg _
  exact div_nonneg (by norm_num) (mul_nonneg Real.pi_pos.le (by nlinarith))

private def tailA (k : ℕ) : ℝ := 2/Real.pi*(1/(2*(k:ℝ)+1))
private theorem tailA_nonneg (k : ℕ) : 0 ≤ tailA k := by unfold tailA; positivity

private def A' (j : ℕ) : ℝ≥0∞ := ENNReal.ofReal (coeff j)
private def layer' (k j : ℕ) : ℝ≥0∞ := if k ≤ j then A' j else 0

private theorem layer'_sum (k : ℕ) : ∑' j, layer' k j = ENNReal.ofReal (tailA k) := by
  let e : ℕ ≃ {j : ℕ // k ≤ j} :=
    { toFun := fun j => ⟨j+k,Nat.le_add_left _ _⟩
      invFun := fun j => j.val-k
      left_inv := fun j => Nat.add_sub_cancel j k
      right_inv := fun j => Subtype.ext (Nat.sub_add_cancel j.property) }
  have ht : HasSum (fun j : ℕ => coeff (j+k)) (tailA k) := coeff_tail_hasSum k
  calc
    _ = ∑' j : {j : ℕ // k ≤ j}, A' j := by
      change _ = ∑' j : Set.Ici k, A' j
      rw [tsum_subtype (Set.Ici k) A']
      apply tsum_congr
      intro j
      simp [layer', Set.indicator]
    _ = ∑' j : ℕ, A' (j+k) := (e.tsum_eq (fun j => A' j)).symm
    _ = _ := by
      unfold A'
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => coeff_nonneg (j+k)) ht.summable,ht.tsum_eq]

private theorem weighted_layer_pair_sum {n : ℕ} (hn : 0 < n) (p : ℕ×ℕ) :
    (∑' k, layer' k p.1*layer' k p.2*ENNReal.ofReal (scaleIncrement n k)) =
      A' p.1*A' p.2*ENNReal.ofReal (truncScale n (min (p.1+1) (p.2+1))) := by
  let s := range (min (p.1+1) (p.2+1))
  have he (k : ℕ) : layer' k p.1*layer' k p.2*ENNReal.ofReal (scaleIncrement n k) =
      (↑s : Set ℕ).indicator (fun k => A' p.1*A' p.2*ENNReal.ofReal (scaleIncrement n k)) k := by
    by_cases h1 : k ≤ p.1 <;> by_cases h2 : k ≤ p.2 <;>
      simp [layer',s,Set.indicator,h1,h2]
  calc
    _ = ∑' k, (↑s : Set ℕ).indicator (fun k => A' p.1*A' p.2*
        ENNReal.ofReal (scaleIncrement n k)) k := tsum_congr he
    _ = _ := by
      rw [← sum_eq_tsum_indicator _ s, ← Finset.mul_sum,
        ← ENNReal.ofReal_sum_of_nonneg (fun k _ => scaleIncrement_nonneg n k)]
      unfold s
      rw [truncScale_sum_increment hn]

private theorem weighted_minsum_ennreal {n : ℕ} (hn : 0 < n) :
    ∑' p : ℕ×ℕ, A' p.1*A' p.2*ENNReal.ofReal (truncScale n (min (p.1+1) (p.2+1))) =
      ∑' k : ℕ, (ENNReal.ofReal (tailA k))^2 * ENNReal.ofReal (scaleIncrement n k) := by
  calc
    _ = ∑' p : ℕ×ℕ, ∑' k, layer' k p.1*layer' k p.2*ENNReal.ofReal (scaleIncrement n k) :=
      tsum_congr (fun p => (weighted_layer_pair_sum hn p).symm)
    _ = ∑' k, ∑' p : ℕ×ℕ, layer' k p.1*layer' k p.2*ENNReal.ofReal (scaleIncrement n k) :=
      ENNReal.tsum_comm
    _ = _ := by
      apply tsum_congr
      intro k
      rw [ENNReal.tsum_mul_right,ENNReal.tsum_prod']
      simp_rw [ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_mul_right,layer'_sum,pow_two]

theorem weighted_minsum_eq_layer {n : ℕ} (hn : 0 < n) :
    ∑' p : ℕ×ℕ, coeff p.1*coeff p.2*truncScale n (min (p.1+1) (p.2+1)) =
      ∑' k : ℕ, (tailA k)^2 * scaleIncrement n k := by
  have h := congrArg ENNReal.toReal (weighted_minsum_ennreal hn)
  have h1 : ∀ p : ℕ×ℕ, A' p.1*A' p.2*ENNReal.ofReal (truncScale n (min (p.1+1) (p.2+1))) ≠ ⊤ :=
    fun _ => ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have h2 : ∀ k : ℕ, (ENNReal.ofReal (tailA k))^2*ENNReal.ofReal (scaleIncrement n k) ≠ ⊤ :=
    fun _ => ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  rw [ENNReal.tsum_toReal_eq h1,ENNReal.tsum_toReal_eq h2] at h
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,A',ENNReal.toReal_ofReal (coeff_nonneg _),
    ENNReal.toReal_ofReal (truncScale_nonneg _ _),ENNReal.toReal_ofReal (tailA_nonneg _),
    ENNReal.toReal_ofReal (scaleIncrement_nonneg _ _)] at h
  exact h

private theorem tailA_bound (k : ℕ) : tailA k ≤ 2/(Real.pi*((k:ℝ)+1)) := by
  have h := one_div_le_one_div_of_le (show 0 < (k:ℝ)+1 by positivity)
    (show (k:ℝ)+1 ≤ 2*(k:ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) k])
  unfold tailA
  calc
    _ ≤ (2/Real.pi)*(1/((k:ℝ)+1)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp [Real.pi_ne_zero, show (k:ℝ)+1 ≠ 0 by positivity]

private theorem tailA_sq_bound (k : ℕ) :
    tailA k^2 ≤ (4/Real.pi^2)*(1/((k:ℝ)+1)^2) := by
  have h := pow_le_pow_left₀ (tailA_nonneg k) (tailA_bound k) 2
  calc
    _ ≤ (2/(Real.pi*((k:ℝ)+1)))^2 := h
    _ = _ := by field_simp; ring

private theorem scaleIncrement_le_two {n : ℕ} (hn : 0 < n) (k : ℕ) :
    scaleIncrement n k ≤ 2 := by
  unfold scaleIncrement
  split_ifs with hk
  · have hnR : (0:ℝ) < n := by exact_mod_cast hn
    have he : (k:ℝ)+1 ≤ n := by exact_mod_cast (show k+1≤n by omega)
    apply (div_le_iff₀ hnR).mpr
    linarith
  · norm_num

private theorem reciprocal_succ_summable : Summable (fun k : ℕ => 1/((k:ℝ)+1)^2) := by
  have h := (Real.summable_one_div_nat_pow (p := 2)).2 (by decide)
  have hz := h.comp_injective (fun i j hij => Nat.add_right_cancel (m:=1) hij :
    Function.Injective (fun i : ℕ => i+1))
  simpa [Function.comp_def] using hz

private theorem layer_summable {n : ℕ} (hn : 0 < n) :
    Summable (fun k : ℕ => tailA k^2*scaleIncrement n k) := by
  apply (reciprocal_succ_summable.mul_left (8/Real.pi^2)).of_nonneg_of_le
    (fun k => mul_nonneg (sq_nonneg _) (scaleIncrement_nonneg _ _))
  intro k
  calc
    _ ≤ tailA k^2*2 := mul_le_mul_of_nonneg_left (scaleIncrement_le_two hn k) (sq_nonneg _)
    _ ≤ ((4/Real.pi^2)*(1/((k:ℝ)+1)^2))*2 :=
      mul_le_mul_of_nonneg_right (tailA_sq_bound k) (by norm_num)
    _ = _ := by ring

private theorem layer_small {n k : ℕ} (hn : 0 < n) (hk : k<n) :
    tailA k^2*scaleIncrement n k ≤ (8/(Real.pi^2*(n:ℝ)))*(1/((k:ℝ)+1)) := by
  have hinc : scaleIncrement n k ≤ 2*((k:ℝ)+1)/(n:ℝ) := by
    unfold scaleIncrement
    rw [if_pos hk]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  calc
    _ ≤ tailA k^2*(2*((k:ℝ)+1)/(n:ℝ)) := mul_le_mul_of_nonneg_left hinc (sq_nonneg _)
    _ ≤ ((4/Real.pi^2)*(1/((k:ℝ)+1)^2))*(2*((k:ℝ)+1)/(n:ℝ)) :=
      mul_le_mul_of_nonneg_right (tailA_sq_bound k) (by positivity)
    _ = _ := by field_simp; ring

private theorem layer_large (n k : ℕ) (hk : n ≤ k) :
    tailA k^2*scaleIncrement n k ≤ (4/Real.pi^2)*(1/((k:ℝ)+1)^2) := by
  unfold scaleIncrement
  rw [if_neg (not_lt.mpr hk),mul_one]
  exact tailA_sq_bound k

private theorem reciprocal_tail_bound {n : ℕ} (hn : 0 < n) :
    ∑' k : ℕ, 1/(((k+n:ℕ):ℝ)+1)^2 ≤ 1/(n:ℝ) := by
  have h := (SineSquareTail.tail_bounds (K:=n+1) (by omega)).2
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have h' : 1/((n:ℝ)+1)+1/((n:ℝ)+1)^2 ≤ 1/(n:ℝ) := by
    field_simp
    nlinarith
  apply le_trans _ h'
  simpa [SineSquareTail.tail, Nat.cast_add,add_assoc] using h

/-- Truncated minimum weighted layer sum, with an explicit logarithmic-scale bound. -/
theorem weighted_truncated_min_bound {n : ℕ} (hn : 0 < n) :
    (∑' p : ℕ×ℕ, coeff p.1*coeff p.2*truncScale n (min (p.1+1) (p.2+1))) ≤
      (8*harmonicPartial n+4)/(Real.pi^2*(n:ℝ)) := by
  let g (k : ℕ) := tailA k^2*scaleIncrement n k
  have hs : Summable g := layer_summable hn
  have ha : (∑ k ∈ range n, g k) ≤ (8/(Real.pi^2*(n:ℝ)))*harmonicPartial n := by
    unfold harmonicPartial
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k hk => layer_small hn (mem_range.mp hk))
  have hshift : Summable (fun k : ℕ => g (k+n)) :=
    hs.comp_injective (fun i j hij => Nat.add_right_cancel (m:=n) hij)
  have hrec : Summable (fun k : ℕ => 1/(((k+n:ℕ):ℝ)+1)^2) :=
    reciprocal_succ_summable.comp_injective (fun i j hij => Nat.add_right_cancel (m:=n) hij)
  have hb : (∑' k : ℕ, g (k+n)) ≤ (4/Real.pi^2)*(1/(n:ℝ)) := by
    have h := hshift.tsum_le_tsum (fun k => layer_large n (k+n) (Nat.le_add_left n k)) (hrec.mul_left _)
    rw [hrec.tsum_mul_left] at h
    exact h.trans (mul_le_mul_of_nonneg_left (reciprocal_tail_bound hn) (by positivity))
  rw [weighted_minsum_eq_layer hn, ← Summable.sum_add_tsum_nat_add n hs]
  calc
    _ ≤ (8/(Real.pi^2*(n:ℝ)))*harmonicPartial n+(4/Real.pi^2)*(1/(n:ℝ)) :=
      add_le_add ha hb
    _ = _ := by ring

#print axioms truncScale_sum_increment
#print axioms weighted_minsum_eq_layer
#print axioms weighted_truncated_min_bound
end SineSquareMinSum
