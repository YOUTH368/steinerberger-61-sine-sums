/- SPDX-License-Identifier: MIT -/
import SharpTentRingTest
import SharpPrefixMassDirect
set_option warningAsError true
noncomputable section
open Set Finset
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier SineSharpLower

theorem tentRing_fract (α x : ℝ) : tentRing α (Int.fract x)=tentRing α x := by
  unfold tentRing circleGap
  rw [Int.fract_fract]

theorem tentRing_zero (α : ℝ) : tentRing α 0=0 := by
  unfold tentRing circleGap
  simp

def sharpIntegerRoot : RationalCyclePoint := ⟨1,by norm_num⟩

theorem sharpIntegerRoot_mem (M : ℕ) (hM : 0<M) : sharpIntegerRoot∈adaptiveCenters M := by
  rw [mem_adaptiveCenters]
  simpa [sharpIntegerRoot] using Nat.succ_le_of_lt hM

theorem tentRing_integer_root (α : ℝ) : tentRing α (rationalCycleReal sharpIntegerRoot)=0 := by
  simp only [rationalCycleReal,sharpIntegerRoot, Rat.cast_one]
  rw [←tentRing_fract,Int.fract_one,tentRing_zero]

/-- Positive tent value at a rational requires denominator >1/α.
This includes the integer root, where positivity is impossible. -/
theorem tentRing_supported_den (α : ℝ) (r : RationalCyclePoint)
    (hpos : 0< tentRing α (rationalCycleReal r)) : 1<α*(r.1.den:ℝ) := by
  let j := sharpCycleNumerator r
  let q := r.1.den
  have hq : 0<q := Rat.den_pos _
  have hj : j<q := sharpCycleNumerator_lt r
  have he : tentRing α (rationalCycleReal r)=tentRing α ((j:ℝ)/(q:ℝ)) := by
    rw [←tentRing_fract,sharpRationalCycle_fract_eq_ratio]
  rw [he] at hpos
  have hj0 : 0<j := by
    by_contra! h
    have hz : j=0 := by omega
    rw [hz,Nat.cast_zero,zero_div,tentRing_zero] at hpos
    exact lt_irrefl _ hpos
  exact tentRing_rational_denominator α q j hq hj0 hj hpos

/-- A single factor of α follows from support: q^{-2p−1}≤α q^{-2p}.
This is enough for the sharp lower bound and avoids detailed tail sums. -/
theorem tentRing_supported_mass_power_sum (M : ℕ) (S : Finset RationalCyclePoint)
    (p : ℝ) (hp : 1<p) (α : ℝ) (hα : 0<α)
    (hS : ∀ r∈S,0< tentRing α (rationalCycleReal r)) :
    (∑ r∈S,(sharpRationalMass (sharpPositivePrefix M) sharpFourierWeight r.1.den)^p/(r.1.den:ℝ))≤
      α*(sharpMassConst^p*(∑' r : RationalCyclePoint,(r.1.den:ℝ)^(-2*p))) := by
  have hS' : Summable (fun r : RationalCyclePoint=>(r.1.den:ℝ)^(-2*p)) := by
    simpa only [neg_mul] using rationalCycle_den_rpow_summable (2*p) (by linarith)
  have hmass (r : RationalCyclePoint) :
      (sharpRationalMass (sharpPositivePrefix M) sharpFourierWeight r.1.den)^p/(r.1.den:ℝ)≤
      sharpMassConst^p*(r.1.den:ℝ)^(-(2*p+1)) := by
    have hq : 0<(r.1.den:ℝ) := by exact_mod_cast Rat.den_pos r.1
    have hnonneg := sharpRationalMass_nonneg (sharpPositivePrefix M) sharpFourierWeight r.1.den
      (fun a _=>sharpPrefix_weight_nonneg a)
    calc
      _ ≤ ((sharpMassConst/(r.1.den:ℝ)^2)^p)/(r.1.den:ℝ) :=
        div_le_div_of_nonneg_right (Real.rpow_le_rpow hnonneg
          (sharpRationalMass_direct_bound _ (fun a ha=>(sharpPositivePrefix_mem M a).mp ha |>.1)
            _ (Rat.den_pos r.1)) (by linarith)) hq.le
      _ = _ := by
        rw [Real.div_rpow sharpMassConst_nonneg (by positivity),
          show (r.1.den:ℝ)^2=(r.1.den:ℝ)^(2:ℝ) by norm_num,←Real.rpow_mul hq.le]
        rw [div_eq_mul_inv,div_eq_mul_inv,←Real.rpow_neg hq.le,←Real.rpow_neg_one,
          mul_assoc,←Real.rpow_add hq]
        congr 2
        ring
  calc
    _ ≤ ∑ r∈S,sharpMassConst^p*(r.1.den:ℝ)^(-(2*p+1)) := Finset.sum_le_sum (fun r _=>hmass r)
    _ ≤ ∑ r∈S,α*(sharpMassConst^p*(r.1.den:ℝ)^(-2*p)) := by
      apply Finset.sum_le_sum
      intro r hr
      have hq : 0<(r.1.den:ℝ) := by exact_mod_cast Rat.den_pos r.1
      have hs := tentRing_supported_den α r (hS r hr)
      have hαq : (r.1.den:ℝ)⁻¹≤α := by rw [←one_div];exact (div_le_iff₀ hq).2 hs.le
      calc
        _ = ((r.1.den:ℝ)⁻¹)*(sharpMassConst^p*(r.1.den:ℝ)^(-2*p)) := by
          rw [←Real.rpow_neg_one,show -(2*p+1)=(-1:ℝ)+(-2*p) by ring,Real.rpow_add hq]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hαq (mul_nonneg (Real.rpow_nonneg sharpMassConst_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    _ = (α*sharpMassConst^p)*∑ r∈S,(r.1.den:ℝ)^(-2*p) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      ring
    _ ≤ (α*sharpMassConst^p)*(∑' r : RationalCyclePoint,(r.1.den:ℝ)^(-2*p)) :=
      mul_le_mul_of_nonneg_left (hS'.sum_le_tsum _ (fun r _=>Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (mul_nonneg hα.le (Real.rpow_nonneg sharpMassConst_nonneg _))
    _ = _ := by ring

#print axioms tentRing_supported_den
#print axioms tentRing_supported_mass_power_sum
end SineSquareTail
