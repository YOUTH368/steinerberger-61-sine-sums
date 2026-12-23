/- SPDX-License-Identifier: MIT -/
import SharpRationalPrefixIndex
set_option warningAsError true
noncomputable section
open Finset Set
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

theorem sharpPrefix_rational_limit (M : ℕ) (r : RationalCyclePoint) (y : ℝ) :
    sharpRationalLimit (sharpPositivePrefix M) sharpFourierWeight r.1.den y=
      -centeredPrefixProfile M (rationalCycleReal r) y := by
  classical
  unfold sharpRationalLimit SharpGrouping.groupedFiniteLimit sharpRationalModes centeredPrefixProfile
  rw [Finset.sum_filter,sharpPositivePrefix,Finset.sum_image (fun _ _ _ _ he=>Nat.succ.inj he),
    neg_mul,neg_neg,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [show Nat.succ a=a+1 by omega,sharpFourierWeight_shift]
  simp only [Nat.cast_add,Nat.cast_one]
  have hc : ((a:ℝ)+1)*rationalCycleReal r∈Set.range (Int.cast : ℤ→ℝ) ↔ r.1.den∣a+1 :=
    modeResonant_rat_iff a r.1
  unfold localModeProfile
  by_cases hd : r.1.den∣a+1
  · rw [if_pos hd,if_pos (hc.mpr hd)]
    ring
  · rw [if_neg hd,if_neg (fun h=>hd (hc.mp h)),mul_zero,mul_zero]

def sharpMassConst : ℝ := (4/Real.pi)*(∑' k : ℕ,(k:ℝ)^(-2:ℝ))

theorem sharpMassConst_nonneg : 0≤ sharpMassConst := by
  unfold sharpMassConst
  exact mul_nonneg (by positivity) (tsum_nonneg fun _=>Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem sharpFourierWeight_inv_square (a : ℕ) (ha : 0<a) :
    sharpFourierWeight a≤(4/Real.pi)*(a:ℝ)^(-2:ℝ) := by
  have haR : (1:ℝ)≤a := by exact_mod_cast ha
  have he : ((a-1:ℕ):ℝ)+1=(a:ℝ) := by exact_mod_cast Nat.sub_add_cancel ha
  unfold sharpFourierWeight sineWeight
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_two]
  rw [←one_div]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

theorem sharpRationalMass_direct_bound (M : Finset ℕ) (hM : ∀ a∈M,0<a)
    (q : ℕ) (hq : 0<q) :
    sharpRationalMass M sharpFourierWeight q≤ sharpMassConst/(q:ℝ)^2 := by
  classical
  let A := sharpRationalModes M q
  let T := A.image (fun a=>a/q)
  have hqR : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  have hdiv (a : ℕ) (ha : a∈A) : q∣a := (Finset.mem_filter.mp ha).2
  have hA (a : ℕ) (ha : a∈A) : 0<a := hM a (Finset.mem_filter.mp ha).1
  have hprod (a : ℕ) (ha : a∈A) : q*(a/q)=a := Nat.mul_div_cancel' (hdiv a ha)
  have hinj : ∀ a∈A,∀ b∈A,a/q=b/q → a=b := by
    intro a ha b hb he
    rw [←hprod a ha,←hprod b hb,he]
  have hsum : Summable (fun k : ℕ=>(k:ℝ)^(-2:ℝ)) := Real.summable_nat_rpow.mpr (by norm_num)
  change (∑ a∈A,sharpFourierWeight a)≤_
  calc
    _ ≤ ∑ a∈A,(4/Real.pi)*(a:ℝ)^(-2:ℝ) :=
      Finset.sum_le_sum (fun a ha=>sharpFourierWeight_inv_square a (hA a ha))
    _ = ((4/Real.pi)*(q:ℝ)^(-2:ℝ))*∑ k∈T,(k:ℝ)^(-2:ℝ) := by
      rw [Finset.mul_sum]
      unfold T
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro a ha
      have hcast : (a:ℝ)=(q:ℝ)*((a/q:ℕ):ℝ) := by exact_mod_cast (hprod a ha).symm
      rw [hcast,Real.mul_rpow hqR.le (Nat.cast_nonneg _)]
      ring
    _ ≤ ((4/Real.pi)*(q:ℝ)^(-2:ℝ))*(∑' k : ℕ,(k:ℝ)^(-2:ℝ)) :=
      mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun _ _=>Real.rpow_nonneg (Nat.cast_nonneg _) _)) (by positivity)
    _ = _ := by unfold sharpMassConst;rw [Real.rpow_neg hqR.le,Real.rpow_two];ring

theorem sharpPrefix_rationalMass_power_sum (M : ℕ) (S : Finset RationalCyclePoint) (p : ℝ) (hp : 1<p) :
    (∑ r∈S,(sharpRationalMass (sharpPositivePrefix M) sharpFourierWeight r.1.den)^p/(r.1.den:ℝ))≤
      sharpMassConst^p*(∑' r : RationalCyclePoint,(r.1.den:ℝ)^(-(2*p+1))) := by
  have hnonneg (r : RationalCyclePoint) :
      0≤ sharpRationalMass (sharpPositivePrefix M) sharpFourierWeight r.1.den :=
    sharpRationalMass_nonneg _ _ _ (fun a _=>sharpPrefix_weight_nonneg a)
  have hS := rationalCycle_den_rpow_summable (2*p+1) (by linarith)
  calc
    _ ≤ ∑ r∈S,sharpMassConst^p*(r.1.den:ℝ)^(-(2*p+1)) := by
      apply Finset.sum_le_sum
      intro r _
      have hq : 0<(r.1.den:ℝ) := by exact_mod_cast Rat.den_pos r.1
      calc
        _ ≤ ((sharpMassConst/(r.1.den:ℝ)^2)^p)/(r.1.den:ℝ) :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow (hnonneg r)
            (sharpRationalMass_direct_bound _ (fun a ha=>(sharpPositivePrefix_mem M a).mp ha |>.1)
              _ (Rat.den_pos r.1)) (by linarith)) hq.le
        _ = _ := by
          rw [Real.div_rpow sharpMassConst_nonneg (by positivity),
            show (r.1.den:ℝ)^2=(r.1.den:ℝ)^(2:ℝ) by norm_num,←Real.rpow_mul hq.le]
          rw [div_eq_mul_inv,div_eq_mul_inv,←Real.rpow_neg hq.le,←Real.rpow_neg_one,
            mul_assoc,←Real.rpow_add hq]
          congr 2
          ring
    _ = sharpMassConst^p*∑ r∈S,(r.1.den:ℝ)^(-(2*p+1)) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hS.sum_le_tsum _ (fun r _=>Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (Real.rpow_nonneg sharpMassConst_nonneg _)

#print axioms sharpPrefix_rational_limit
#print axioms sharpRationalMass_direct_bound
#print axioms sharpPrefix_rationalMass_power_sum
end SineSquareTail
