/- SPDX-License-Identifier: MIT -/
import QuarticFiniteDenominatorPhase
import NormalizedQuarticTruncatedPhaseThree
import PhaseSevenPeriod
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
open scoped BigOperators Topology
namespace SineResonance
open SineSquareTail SingleModeSuperquadratic Stein61Rate NormalizedQuarticGap

theorem modeEvenCoefficient_three_phase (Q h m : ℕ) (hQ:0<Q) (hr:(m*h)%Q≠0) :
    modeEvenCoefficient Q h 3 m =
      phaseSeven (((m*gridReducedNumer Q h:ℕ):ℝ)*Real.pi/(gridReducedDenom Q h:ℝ))/2 := by
  unfold modeEvenCoefficient
  rw [if_neg hr]
  have he := phaseSeven_add_nat_mul_pi (modeAngle Q h m) (m*h/Q)
  rw [modeAngle_reduced_shift Q h m hQ] at he
  rw [he]
  unfold phaseSeven
  norm_num
  ring

/-- The finite actual j=3 correction is exactly the phaseSeven-weighted
truncated component indexed by the reduced denominator and numerator. -/
theorem actual_finite_phase_bridge_three (M Q h : ℕ) (hQ:0<Q) :
    finitePhaseCorrection (sharpPositivePrefix M) sharpFourierWeight Q h 3 =
      truncatedD3 M (gridReducedDenom Q h) (gridReducedNumer Q h) := by
  unfold finitePhaseCorrection truncatedD3
  unfold nonresonantModes
  rw [Finset.sum_filter,sharpPositivePrefix_succ_image,Finset.sum_image (fun a _ b _ he=>by omega)]
  rw [←sharpPositivePrefix_succ_image]
  let q := gridReducedDenom Q h
  let a := gridReducedNumer Q h
  have he : ∑ k∈range M,
      (if (k+1)*h%Q≠0 then modeEvenCoefficient Q h 3 (k+1)*sharpFourierWeight (k+1)*
        (∫ y,finiteResProfile (resonantModes (sharpPositivePrefix M) Q h) sharpFourierWeight y^3*modeCos (k+1) y)
       else 0) = (1/2:ℝ)*∑ k∈range M,truncatedBTerm M q k*phaseSeven (((k+1)*a:ℕ)*Real.pi/(q:ℝ)) := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro k hk
    unfold truncatedBTerm
    have hres := grid_resonance_iff_dvd Q h (k+1) hQ
    change (k+1)*h%Q=0 ↔ q∣k+1 at hres
    by_cases hd:q∣k+1
    · simp [hd,hres.mpr hd]
    · have hr : (k+1)*h%Q≠0 := fun hr=>hd (hres.mp hr)
      rw [if_neg hd,if_pos hr,modeEvenCoefficient_three_phase Q h _ hQ hr]
      have hw := qWeight_eq_actual 1 k (by decide)
      rw [one_mul] at hw
      rw [hw]
      unfold truncatedCubicCoefficient
      have hp (y : ℝ) : truncatedResProfile M q y =
          finiteResProfile (resonantModes (sharpPositivePrefix M) Q h) sharpFourierWeight y :=
        truncatedResProfile_grid_eq M Q h hQ y
      simp_rw [hp,modeCos]
      change phaseSeven (((k+1)*a:ℕ)*Real.pi/(q:ℝ))/2*sharpFourierWeight (k+1)*_ = _
      ring
  change _=2*∑ k∈range M,truncatedBTerm M q k*phaseSeven (((k+1)*a:ℕ)*Real.pi/(q:ℝ))
  rw [he]
  ring

theorem actual_finite_grid_phase_bridge_three (M Q : ℕ) (hQ:0<Q) (r : ℝ) :
    finiteGridPhaseCorrection (sharpPositivePrefix M) sharpFourierWeight Q 3 r =
      truncatedD3 M (gridDenom Q r) (gridNumer Q r) :=
  actual_finite_phase_bridge_three M Q _ hQ


#print axioms modeEvenCoefficient_three_phase
#print axioms actual_finite_phase_bridge_three
#print axioms actual_finite_grid_phase_bridge_three
end SineResonance
