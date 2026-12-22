/- SPDX-License-Identifier: MIT -/
import SquareGridTarget
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory
open scoped ENNReal BigOperators
namespace SineSquareTail

abbrev SquareGridIndex :=
  Σ z : ℕ×ℕ, Fin ((z.1+1).gcd (z.2+1))

noncomputable def squareGridPoint (i : SquareGridIndex) : ℝ :=
  (i.2.val:ℝ)/(((i.1.1+1).gcd (i.1.2+1):ℕ):ℝ)

noncomputable def squareGridMeasure (a : ℕ → ℝ) : Measure ℝ :=
  Measure.sum (fun i : SquareGridIndex =>
    ENNReal.ofReal (squareGridWeight a i.1) • Measure.dirac (squareGridPoint i))

theorem squareGridSigma_summable (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (hs : Summable a) :
    Summable (fun i : SquareGridIndex => squareGridWeight a i.1) := by
  apply (summable_sigma_of_nonneg (fun i => squareGridWeight_nonneg a ha i.1)).2
  refine ⟨fun _ => Summable.of_finite, ?_⟩
  have h := (hs.mul_of_nonneg hs ha ha).div_const 2
  apply h.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => squareGridWeight_nonneg a ha _) 
  intro z
  rw [tsum_fintype]
  change (∑ _b : Fin ((z.1+1).gcd (z.2+1)), squareGridWeight a z) ≤ _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_comm]
  exact squareGridWeight_mass_bound a ha z

set_option maxHeartbeats 2000000 in
theorem squareGridMeasure_finite (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (hs : Summable a) :
    IsFiniteMeasure (squareGridMeasure a) := by
  refine ⟨?_⟩
  rw [squareGridMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,mul_one]
  have he := ENNReal.ofReal_tsum_of_nonneg (f := fun i : SquareGridIndex => squareGridWeight a i.1)
    (fun i => squareGridWeight_nonneg a ha i.1) (squareGridSigma_summable a ha hs)
  rw [← he]
  exact ENNReal.ofReal_lt_top

theorem squareGridMeasure_integral (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (hs : Summable a)
    (ψ : ℝ → ℝ) (B : ℝ) (_hB : 0 ≤ B) (hψ : ∀ x, |ψ x| ≤ B) :
    (∫ x, ψ x ∂squareGridMeasure a) = squareGridEval a ψ := by
  have hS : Summable (fun i : SquareGridIndex => squareGridWeight a i.1 * ψ (squareGridPoint i)) := by
    apply Summable.of_norm
    apply ((squareGridSigma_summable a ha hs).mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro i
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (squareGridWeight_nonneg a ha i.1)]
    exact mul_le_mul_of_nonneg_left (hψ _) (squareGridWeight_nonneg a ha i.1)
  rw [squareGridMeasure, integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
  simp_rw [ENNReal.toReal_ofReal (squareGridWeight_nonneg a ha _),smul_eq_mul]
  rw [hS.tsum_sigma' (fun _ => Summable.of_finite)]
  unfold squareGridEval
  apply tsum_congr
  intro z
  rw [tsum_fintype]
  change (∑ b : Fin ((z.1+1).gcd (z.2+1)), squareGridWeight a z * ψ ((b.val:ℝ)/(((z.1+1).gcd (z.2+1):ℕ):ℝ))) = _
  rw [← Finset.mul_sum]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun r : ℕ => ψ ((r:ℝ)/(((z.1+1).gcd (z.2+1):ℕ):ℝ))) _

theorem squareGridMeasure_rational_atom (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (hs : Summable a)
    (p q : ℕ) (hq : 0 < q) (hp : p < q) (hcop : q.Coprime p) :
    (squareGridMeasure a).real {((p:ℝ)/(q:ℝ))} =
      ∑' z : ℕ×ℕ, if q ∣ z.1+1 ∧ q ∣ z.2+1 then squareGridWeight a z else 0 := by
  classical
  let ψ : ℝ → ℝ := fun x => if x=(p:ℝ)/(q:ℝ) then 1 else 0
  have hψ (x : ℝ) : |ψ x| ≤ 1 := by dsimp [ψ]; split_ifs <;> norm_num
  have h := squareGridMeasure_integral a ha hs ψ 1 (by norm_num) hψ
  have he : ψ = ({(p:ℝ)/(q:ℝ)} : Set ℝ).indicator 1 := by
    funext x
    simp [ψ, Set.indicator]
  rw [he,integral_indicator_one (MeasurableSet.singleton _)] at h
  rw [← he] at h
  rw [h]
  unfold squareGridEval
  apply tsum_congr
  intro z
  have hg : 0 < (z.1+1).gcd (z.2+1) := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)
  rw [show (∑ r ∈ Finset.range ((z.1+1).gcd (z.2+1)), ψ ((r:ℝ)/((z.1+1).gcd (z.2+1):ℕ))) =
      if q ∣ (z.1+1).gcd (z.2+1) then 1 else 0 by
    exact rational_grid_indicator _ p q hg hq hp hcop]
  simp only [Nat.dvd_gcd_iff]
  split_ifs <;> ring

theorem squareGridMeasure_supported_rational (a : ℕ → ℝ) :
    squareGridMeasure a (Set.range (fun r : ℚ => (r:ℝ)))ᶜ = 0 := by
  rw [squareGridMeasure, Measure.sum_apply_of_countable]
  rw [ENNReal.tsum_eq_zero]
  intro i
  have hmem : squareGridPoint i ∈ Set.range (fun r : ℚ => (r:ℝ)) := by
    refine ⟨(i.2.val:ℚ)/((i.1.1+1).gcd (i.1.2+1):ℕ), ?_⟩
    unfold squareGridPoint
    push_cast
    rfl
  rw [Measure.smul_apply, Measure.dirac_apply, Set.indicator_of_notMem (by simpa using hmem),smul_eq_mul,mul_zero]

#print axioms squareGridMeasure_supported_rational
#print axioms squareGridMeasure_rational_atom
#print axioms squareGridMeasure_finite
#print axioms squareGridMeasure_integral
end SineSquareTail
