/- SPDX-License-Identifier: MIT -/
import QuarticFiniteDenominatorCounting
import NormalizedQuarticTruncatedProfile
import NormalizedQuarticFiniteProxyBridge
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
open scoped BigOperators Topology
namespace SineResonance
open SineSquareTail SingleModeSuperquadratic Stein61Rate NormalizedQuarticGap

/-- The fivefold sine quotient is unchanged when a whole pi is added:
both numerator and denominator pick up the same odd-power sign. -/
theorem phaseFive_add_nat_mul_pi (x : ℝ) (n : ℕ) :
    phaseFive (x+(n:ℝ)*Real.pi)=phaseFive x := by
  unfold phaseFive
  rw [show 5*(x+(n:ℝ)*Real.pi)=5*x+((5*n:ℕ):ℝ)*Real.pi by push_cast; ring,
    Real.sin_add_nat_mul_pi,Real.sin_add_nat_mul_pi,pow_mul,
    show (-1:ℝ)^5= -1 by norm_num]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))

/-- The finite grid mode angle is the reduced rational mode angle modulo
a whole pi. The shift is exactly the Euclidean quotient of m*h by Q. -/
theorem modeAngle_reduced_shift (Q h m : ℕ) (hQ : 0<Q) :
    modeAngle Q h m+((m*h/Q:ℕ):ℝ)*Real.pi =
      ((m*gridReducedNumer Q h:ℕ):ℝ)*Real.pi/(gridReducedDenom Q h:ℝ) := by
  have hQ' : (Q:ℝ)≠0 := by exact_mod_cast hQ.ne'
  have he : (((m*h)%Q:ℕ):ℝ)+(Q:ℝ)*(((m*h)/Q:ℕ):ℝ)=(m:ℝ)*(h:ℝ) := by
    exact_mod_cast Nat.mod_add_div (m*h) Q
  have hr := gridCenter_reduced Q h hQ
  unfold rationalCenter at hr
  calc
    _ = Real.pi*((((m*h)%Q:ℕ):ℝ)+(Q:ℝ)*(((m*h)/Q:ℕ):ℝ))/(Q:ℝ) := by
      unfold modeAngle
      field_simp [hQ']
    _ = (m:ℝ)*Real.pi*((h:ℝ)/(Q:ℝ)) := by rw [he]; ring
    _ = _ := by
      rw [hr,Nat.cast_mul]
      ring

theorem modeAngle_sin_ne_zero (Q h m : ℕ) (hQ : 0<Q) (hr : (m*h)%Q≠0) :
    Real.sin (modeAngle Q h m)≠0 := by
  have hlt : (m*h)%Q<Q := Nat.mod_lt _ hQ
  have hd : ¬Q∣(m*h)%Q := by
    intro hd
    exact (not_lt_of_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hr) hd)) hlt
  unfold modeAngle
  rw [mul_comm Real.pi]
  exact sin_rational_nonzero Q _ hQ hd

theorem modeEvenCoefficient_zero_exact (Q h m : ℕ) (hQ : 0<Q) :
    modeEvenCoefficient Q h 0 m=1/2 := by
  unfold modeEvenCoefficient
  by_cases hr : (m*h)%Q=0
  · simp [hr]
  · rw [if_neg hr]
    norm_num
    have hs := modeAngle_sin_ne_zero Q h m hQ hr
    field_simp [hs]

theorem modeEvenCoefficient_two_phase (Q h m : ℕ) (hQ:0<Q) (hr:(m*h)%Q≠0) :
    modeEvenCoefficient Q h 2 m =
      phaseFive (((m*gridReducedNumer Q h:ℕ):ℝ)*Real.pi/(gridReducedDenom Q h:ℝ))/2 := by
  unfold modeEvenCoefficient
  rw [if_neg hr]
  have he := phaseFive_add_nat_mul_pi (modeAngle Q h m) (m*h/Q)
  rw [modeAngle_reduced_shift Q h m hQ] at he
  rw [he]
  unfold phaseFive
  norm_num
  ring

theorem sharpPositivePrefix_succ_image (M : ℕ) :
    sharpPositivePrefix M = (Finset.range M).image (fun k=>k+1) := rfl

/-- The finite actual zero-residue nonresonant correction is exactly the
truncated B component indexed by the reduced denominator. -/
theorem actual_finite_phase_bridge_zero (M Q h : ℕ) (hQ:0<Q) :
    finitePhaseCorrection (sharpPositivePrefix M) sharpFourierWeight Q h 0 =
      truncatedB M (gridReducedDenom Q h) := by
  unfold finitePhaseCorrection truncatedB
  unfold nonresonantModes
  rw [Finset.sum_filter,sharpPositivePrefix_succ_image,Finset.sum_image (fun a _ b _ he=>by omega)]
  simp_rw [modeEvenCoefficient_zero_exact Q h _ hQ]
  rw [←sharpPositivePrefix_succ_image]
  let q := gridReducedDenom Q h
  have he : ∑ k∈range M,
      (if (k+1)*h%Q≠0 then (1/2:ℝ)*sharpFourierWeight (k+1)*
        (∫ y,finiteResProfile (resonantModes (sharpPositivePrefix M) Q h) sharpFourierWeight y^3*modeCos (k+1) y)
       else 0) = (1/2:ℝ)*∑ k∈range M,truncatedBTerm M q k := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro k hk
    unfold truncatedBTerm
    have hres := grid_resonance_iff_dvd Q h (k+1) hQ
    change (k+1)*h%Q=0 ↔ q∣k+1 at hres
    by_cases hd:q∣k+1
    · simp [hd,hres.mpr hd]
    · rw [if_neg hd,if_pos (fun hr=>hd (hres.mp hr))]
      have hw := qWeight_eq_actual 1 k (by decide)
      rw [one_mul] at hw
      rw [hw]
      unfold truncatedCubicCoefficient
      have hp (y : ℝ) : truncatedResProfile M q y =
          finiteResProfile (resonantModes (sharpPositivePrefix M) Q h) sharpFourierWeight y :=
        truncatedResProfile_grid_eq M Q h hQ y
      simp_rw [hp,modeCos]
      ring
  change _=2*∑ k∈range M,truncatedBTerm M q k
  rw [he]
  ring

/-- The finite actual j=2 correction is exactly the phaseFive-weighted
truncated component indexed by the reduced denominator and numerator. -/
theorem actual_finite_phase_bridge_two (M Q h : ℕ) (hQ:0<Q) :
    finitePhaseCorrection (sharpPositivePrefix M) sharpFourierWeight Q h 2 =
      truncatedD2 M (gridReducedDenom Q h) (gridReducedNumer Q h) := by
  unfold finitePhaseCorrection truncatedD2
  unfold nonresonantModes
  rw [Finset.sum_filter,sharpPositivePrefix_succ_image,Finset.sum_image (fun a _ b _ he=>by omega)]
  rw [←sharpPositivePrefix_succ_image]
  let q := gridReducedDenom Q h
  let a := gridReducedNumer Q h
  have he : ∑ k∈range M,
      (if (k+1)*h%Q≠0 then modeEvenCoefficient Q h 2 (k+1)*sharpFourierWeight (k+1)*
        (∫ y,finiteResProfile (resonantModes (sharpPositivePrefix M) Q h) sharpFourierWeight y^3*modeCos (k+1) y)
       else 0) = (1/2:ℝ)*∑ k∈range M,truncatedBTerm M q k*phaseFive (((k+1)*a:ℕ)*Real.pi/(q:ℝ)) := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro k hk
    unfold truncatedBTerm
    have hres := grid_resonance_iff_dvd Q h (k+1) hQ
    change (k+1)*h%Q=0 ↔ q∣k+1 at hres
    by_cases hd:q∣k+1
    · simp [hd,hres.mpr hd]
    · have hr : (k+1)*h%Q≠0 := fun hr=>hd (hres.mp hr)
      rw [if_neg hd,if_pos hr,modeEvenCoefficient_two_phase Q h _ hQ hr]
      have hw := qWeight_eq_actual 1 k (by decide)
      rw [one_mul] at hw
      rw [hw]
      unfold truncatedCubicCoefficient
      have hp (y : ℝ) : truncatedResProfile M q y =
          finiteResProfile (resonantModes (sharpPositivePrefix M) Q h) sharpFourierWeight y :=
        truncatedResProfile_grid_eq M Q h hQ y
      simp_rw [hp,modeCos]
      change phaseFive (((k+1)*a:ℕ)*Real.pi/(q:ℝ))/2*sharpFourierWeight (k+1)*_ = _
      ring
  change _=2*∑ k∈range M,truncatedBTerm M q k*phaseFive (((k+1)*a:ℕ)*Real.pi/(q:ℝ))
  rw [he]
  ring

theorem actual_finite_grid_phase_bridge_zero (M Q : ℕ) (hQ:0<Q) (r : ℝ) :
    finiteGridPhaseCorrection (sharpPositivePrefix M) sharpFourierWeight Q 0 r =
      truncatedB M (gridDenom Q r) :=
  actual_finite_phase_bridge_zero M Q _ hQ

theorem actual_finite_grid_phase_bridge_two (M Q : ℕ) (hQ:0<Q) (r : ℝ) :
    finiteGridPhaseCorrection (sharpPositivePrefix M) sharpFourierWeight Q 2 r =
      truncatedD2 M (gridDenom Q r) (gridNumer Q r) :=
  actual_finite_phase_bridge_two M Q _ hQ

#print axioms phaseFive_add_nat_mul_pi
#print axioms modeAngle_reduced_shift
#print axioms actual_finite_grid_phase_bridge_zero
#print axioms actual_finite_grid_phase_bridge_two
end SineResonance
