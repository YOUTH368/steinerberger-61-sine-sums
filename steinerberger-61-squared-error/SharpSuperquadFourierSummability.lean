/- SPDX-License-Identifier: MIT -/
import SharpSubquadraticFourierWeights
import SuperquadFourierWeightCore
set_option warningAsError true
noncomputable section
open Finset Set
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

theorem sharpSuperWeight_sum_le_one (M : Finset ℕ) (hM : ∀ a∈M,0<a) :
    (∑ a∈M,sharpFourierWeight a)≤1 :=
  SuperquadFourierCore.sharpSuperWeight_sum_le_one M hM

/-- Uniform summability of actual coefficients with sublinear growth and log. -/
theorem sharpSuperWeight_summable_power_log (β : ℝ) (hβ1 : β<1) :
    Summable (fun a : ℕ=>sharpFourierWeight a*(a:ℝ)^β*(1+Real.log (a:ℝ))) :=
  SuperquadFourierCore.sharpSuperWeight_summable_power_log β hβ1

def sharpSuperLogMoment (β : ℝ) : ℝ :=
  ∑' a : ℕ, sharpFourierWeight a*(a:ℝ)^β*(1+Real.log (a:ℝ))

theorem sharpSuperLogMoment_nonneg (β : ℝ) : 0≤sharpSuperLogMoment β :=
  SuperquadFourierCore.sharpSuperLogMoment_nonneg β

theorem sharpSuperLogMoment_sum_le (M : Finset ℕ) (β : ℝ) (hβ1 : β<1) :
    (∑ a∈M,sharpFourierWeight a*(a:ℝ)^β*(1+Real.log (a:ℝ)))≤sharpSuperLogMoment β :=
  SuperquadFourierCore.sharpSuperLogMoment_sum_le M β hβ1

#print axioms sharpSuperWeight_sum_le_one
#print axioms sharpSuperWeight_summable_power_log
#print axioms sharpSuperLogMoment_sum_le
end SineSquareTail
