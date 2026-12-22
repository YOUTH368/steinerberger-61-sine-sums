/- SPDX-License-Identifier: MIT -/
import AdaptiveCenterMoments
import AdaptiveRateAssembly
set_option warningAsError true
noncomputable section
open Finset
namespace SineSquareTail

/-- Denominator-wise weighted first moments of any finite rational center
set, with no need to enumerate all reduced rationals explicitly. -/
theorem adaptiveCenter_weighted_first_bound (S : Finset RationalCyclePoint) (M : ℕ)
    (hS : ∀ r∈S, r.1.den≤M) (p : ℝ) (hp : 1<p)
    (w : ℕ→ℝ) (hw : ∀ q∈positiveDenominators M,0≤w q) :
    (∑ r∈S, w r.1.den*adaptiveCenterD M r)≤
      (adaptiveMomentConst p)^(1/p)*
        (∑ q∈positiveDenominators M, w q*(q:ℝ)^(2-1/p)) := by
  classical
  let T := positiveDenominators M
  have hmaps : ∀ r∈S,r.1.den∈T := by
    intro r hr
    exact Finset.mem_erase.mpr ⟨(Rat.den_pos r.1).ne',Finset.mem_range.mpr (Nat.lt_succ_of_le (hS r hr))⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun r => w r.1.den*adaptiveCenterD M r),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  let A := S.filter (fun r => r.1.den=q)
  have hA : ∀ r∈A, r.1.den=q := fun r hr => (Finset.mem_filter.mp hr).2
  have hq0 := (positiveDenominators_bounds hq).1
  have hmoment := adaptiveCenterFiber_firstMoment A q M hq0 hA p hp
  calc
    _ = w q*(∑ r∈A,adaptiveCenterD M r) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      rw [hA r hr]
    _ ≤ w q*((adaptiveMomentConst p)^(1/p)*(q:ℝ)^(2-1/p)) :=
      mul_le_mul_of_nonneg_left hmoment (hw q hq)
    _ = _ := by ring

/-- Denominator-wise weighted pth moments, including actual adaptive window
length or any other nonnegative weight. -/
theorem adaptiveCenter_weighted_p_bound (S : Finset RationalCyclePoint) (M : ℕ)
    (hS : ∀ r∈S, r.1.den≤M) (p : ℝ) (hp : 1<p)
    (w : ℕ→ℝ) (hw : ∀ q∈positiveDenominators M,0≤w q) :
    (∑ r∈S, w r.1.den*(adaptiveCenterD M r)^p) ≤
      adaptiveMomentConst p*(∑ q∈positiveDenominators M, w q*(q:ℝ)^p) := by
  classical
  let T := positiveDenominators M
  have hmaps : ∀ r∈S,r.1.den∈T := by
    intro r hr
    exact Finset.mem_erase.mpr ⟨(Rat.den_pos r.1).ne',Finset.mem_range.mpr (Nat.lt_succ_of_le (hS r hr))⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun r => w r.1.den*(adaptiveCenterD M r)^p),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  let A := S.filter (fun r => r.1.den=q)
  have hA : ∀ r∈A, r.1.den=q := fun r hr => (Finset.mem_filter.mp hr).2
  have hq0 := (positiveDenominators_bounds hq).1
  have hmoment := adaptiveCenterFiber_pMoment A q M hq0 hA p hp
  calc
    _ = w q*(∑ r∈A,(adaptiveCenterD M r)^p) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      rw [hA r hr]
    _ ≤ w q*(adaptiveMomentConst p*(q:ℝ)^p) :=
      mul_le_mul_of_nonneg_left hmoment (hw q hq)
    _ = _ := by ring

/-- The exact two linear center sums required by the adaptive local
profile integral are bounded by the corresponding model series. -/
theorem adaptiveCenter_linear_bounds (S : Finset RationalCyclePoint) (n M : ℕ)
    (hS : ∀ r∈S,r.1.den≤M) (p : ℝ) (hp : 1<p) (hp2 : p≠2) :
    (∑ r∈S,(r.1.den:ℝ)^(-2*(p-1))*adaptiveCenterD M r)≤
      (adaptiveMomentConst p)^(1/p)*denominatorPowerSum M (linearFirstExponent p) ∧
    (∑ r∈S,((r.1.den:ℝ)^(-3*(p-1))*
      adaptiveJ p (adaptiveRescaledRadius n M r.1.den))*adaptiveCenterD M r)≤
      (adaptiveMomentConst p)^(1/p)*adaptiveLinearSecondSum n M p := by
  constructor
  · have h := adaptiveCenter_weighted_first_bound S M hS p hp
      (fun q => (q:ℝ)^(-2*(p-1))) (fun q _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    refine h.trans_eq ?_
    unfold denominatorPowerSum
    congr 1
    apply Finset.sum_congr rfl
    intro q hq
    have hq0 : 0<(q:ℝ) := by exact_mod_cast (positiveDenominators_bounds hq).1
    rw [← Real.rpow_add hq0]
    unfold linearFirstExponent
    congr 1
    ring
  · have h := adaptiveCenter_weighted_first_bound S M hS p hp
      (fun q => (q:ℝ)^(-3*(p-1))*adaptiveJ p (adaptiveRescaledRadius n M q))
      (fun q _ => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (adaptiveJ_nonneg hp2))
    refine h.trans_eq ?_
    unfold adaptiveLinearSecondSum
    congr 1
    apply Finset.sum_congr rfl
    intro q hq
    have hq0 : 0<(q:ℝ) := by exact_mod_cast (positiveDenominators_bounds hq).1
    rw [mul_comm ((q:ℝ)^(-3*(p-1))) (adaptiveJ p _),mul_assoc,← Real.rpow_add hq0,
      mul_comm (adaptiveJ p _)]
    unfold linearSecondExponent
    congr 2
    ring

theorem positiveDenominators_card (M : ℕ) : (positiveDenominators M).card=M := by
  unfold positiveDenominators
  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.zero_lt_succ M)),Finset.card_range]
  omega

theorem adaptive_window_power_sum (n M : ℕ) (hM : 0<M) (p : ℝ) (hp : 1<p) :
    (∑ q∈positiveDenominators M, adaptiveRescaledRadius n M q*(q:ℝ)^p)≤
      (n:ℝ)/8*(M:ℝ)^(p-1) := by
  have hM0 : 0<(M:ℝ) := by exact_mod_cast hM
  have hn0 : 0≤(n:ℝ) := by positivity
  have hpoint (q : ℕ) (hq : q∈positiveDenominators M) :
      adaptiveRescaledRadius n M q*(q:ℝ)^p≤
        ((n:ℝ)/(8*(M:ℝ)))*(M:ℝ)^(p-1) := by
    have hq0 : 0<(q:ℝ) := by exact_mod_cast (positiveDenominators_bounds hq).1
    have hqM : (q:ℝ)≤M := by exact_mod_cast (positiveDenominators_bounds hq).2
    calc
      _ = ((n:ℝ)/(8*(M:ℝ)))*(q:ℝ)^(p-1) := by
        unfold adaptiveRescaledRadius
        have he : (q:ℝ)^p=(q:ℝ)^(p-1)*(q:ℝ) := by
          calc
            _ = (q:ℝ)^((p-1)+1) := by congr 1; ring
            _ = _ := by rw [Real.rpow_add hq0,Real.rpow_one]
        rw [he]
        field_simp [hM0.ne',hq0.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hq0.le hqM (by linarith)) (by positivity)
  calc
    _ ≤ ∑ q∈positiveDenominators M, ((n:ℝ)/(8*(M:ℝ)))*(M:ℝ)^(p-1) := Finset.sum_le_sum hpoint
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,positiveDenominators_card]
      field_simp [hM0.ne']

/-- The full nonlinear inner error (before the fixed local comparator
constant) has the same n^(1-p)M^(p-1) scale as the exterior contribution. -/
theorem adaptiveCenter_nonlinear_bound (S : Finset RationalCyclePoint)
    (n M : ℕ) (hn : 0<n) (hM : 0<M)
    (hS : ∀ r∈S,r.1.den≤M) (p : ℝ) (hp : 1<p) :
    (∑ r∈S, adaptiveRescaledRadius n M r.1.den*(adaptiveCenterD M r)^p)/(n:ℝ)^p≤
      (adaptiveMomentConst p/8)*(n:ℝ)^(1-p)*(M:ℝ)^(p-1) := by
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have h := adaptiveCenter_weighted_p_bound S M hS p hp
    (fun q => adaptiveRescaledRadius n M q) (fun q hq => by
      unfold adaptiveRescaledRadius
      positivity)
  have h' := h.trans (mul_le_mul_of_nonneg_left
    (adaptive_window_power_sum n M hM p hp) (adaptiveMomentConst_nonneg p))
  calc
    _ ≤ adaptiveMomentConst p*((n:ℝ)/8*(M:ℝ)^(p-1))/(n:ℝ)^p :=
      div_le_div_of_nonneg_right h' (Real.rpow_nonneg hn0.le _)
    _ = _ := by
      rw [Real.rpow_sub hn0,Real.rpow_one]
      ring

#print axioms adaptiveCenter_nonlinear_bound
#print axioms adaptiveCenter_weighted_first_bound
#print axioms adaptiveCenter_weighted_p_bound
#print axioms adaptiveCenter_linear_bounds
end SineSquareTail
