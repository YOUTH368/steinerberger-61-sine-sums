/- SPDX-License-Identifier: MIT -/
import QuarticOriginalMeasureTransfer
import SharpRationalPrefixIndex
import Mathlib.Data.Nat.Factorial.Basic
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology Interval
namespace SineResonance
open SineSquareTail Stein61 Stein61Rate Stein61Fourier SineMovingRing

theorem positive_sharpFourierWeight (m : ℕ) : 0<sharpFourierWeight m := by
  unfold sharpFourierWeight sineWeight
  have hm : 0≤((m-1:ℕ):ℝ) := Nat.cast_nonneg _
  have hden : 0<4*(((m-1:ℕ):ℝ)+1)^2-1 := by nlinarith
  positivity

theorem canonicalQuarticPrefix_tail (n M : ℕ) (x : ℝ) :
    finiteModeTail (sharpPositivePrefix M) sharpFourierWeight n x =
      -centeredErrorPrefix n M x := by
  unfold finiteModeTail
  exact sharpPrefix_signed_fourier n M x

theorem canonicalQuarticPrefix_power (n M : ℕ) (x : ℝ) :
    |finiteModeTail (sharpPositivePrefix M) sharpFourierWeight n x|^(4:ℝ) =
      |centeredErrorPrefix n M x|^(4:ℝ) := by
  rw [canonicalQuarticPrefix_tail,abs_neg]

/-- The remaining analytic premise is precisely the uniform n-scaled
actual-vs-canonical-finite-prefix tested error. The denominator 2 M!
is a common multiple, with exact finite modes 1,…,M and actual weights.
All arithmetic, norm, measure and oscillating-subsequence transfer
steps are unconditional. -/
theorem originalQuarticRawMaxMeasure_no_limit_of_canonical_cutoff
    (ε : ℕ→ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hcut : ∀ᶠ M in atTop,∀ᶠ n in atTop,∀ ψ : ℝ→ℝ,
      Measurable ψ→Function.Periodic ψ 1→(∀ x,|ψ x|≤1)→
        (∀ x y,|ψ x-ψ y|≤|x-y|)→
        |originalQuarticScaledTest n ψ-
          finiteQuarticRawDiscrepancy (sharpPositivePrefix M) sharpFourierWeight
            (2*Nat.factorial M) n ψ|≤ε M) :
    ¬∃ L : ℝ,Tendsto (fun n : ℕ=>(n:ℝ)*
      powerMeasureBLNorm (actualFinitePowerMeasure n 4) (actualAtomPowerMeasure 4) 2)
      atTop (𝓝 L) := by
  apply originalQuarticRawMaxMeasure_no_limit_of_test_cutoff sharpPositivePrefix sharpFourierWeight
    Nat.factorial ε (positive_sharpFourierWeight 1) (positive_sharpFourierWeight 2) hε
  · exact Eventually.of_forall Nat.factorial_pos
  · exact Eventually.of_forall (fun M m hm=>(sharpPositivePrefix_mem M m).1 hm |>.1)
  · apply Eventually.of_forall
    intro M m hm
    obtain ⟨hm0,hmM⟩ := (sharpPositivePrefix_mem M m).1 hm
    exact (Nat.dvd_factorial hm0 hmM).trans (Nat.dvd_mul_left _ _)
  · exact Eventually.of_forall (fun _ m _=>(positive_sharpFourierWeight m).le)
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with M hM
    exact (sharpPositivePrefix_mem M 1).2 ⟨by norm_num,by omega⟩
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with M hM
    exact (sharpPositivePrefix_mem M 2).2 ⟨by norm_num,hM⟩
  · exact hcut

#print axioms positive_sharpFourierWeight
#print axioms canonicalQuarticPrefix_power
#print axioms originalQuarticRawMaxMeasure_no_limit_of_canonical_cutoff
end SineResonance
