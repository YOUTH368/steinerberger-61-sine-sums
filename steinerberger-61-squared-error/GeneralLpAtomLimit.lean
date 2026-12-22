/- SPDX-License-Identifier: MIT -/
import GeneralLpRatBridge
import ActualPResonanceMass
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace SineSquareTail
open SineGeneralP

def actualRationalTestMass (p : ℝ) (ψ : ℝ→ℝ) (r : RationalCyclePoint) : ℝ :=
  ψ (rationalCycleReal r)*actualDenominatorMass p (r.1.den:ℝ)

/-- The actual finite-mode weak limits converge to the countable rational
atom law with explicit denominator masses. -/
theorem actual_prefix_weak_limits_tendsto (p : ℝ) (hp : 1<p) (ψ : ℝ→ℝ)
    (G : ℝ) (hG : 0≤G) (hb : ∀ x, |ψ x|≤G) :
    Tendsto (fun M : ℕ => ∑ r∈prefixResonantCenters M (prefixCycleShift M) (prefixCycleShift M+1),
      ψ r*(∫ y, |centeredPrefixProfile M r y|^p)) atTop
      (𝓝 (∑' r : RationalCyclePoint, actualRationalTestMass p ψ r)) := by
  simp_rw [prefix_cycle_sum_eq_rational_tsum _ p (by linarith : 0<p) ψ]
  let C := ‖(cosTailErrorProfile_memLp p hp).toLp cosTailErrorProfile‖
  let D := ((2*Real.pi/9)*C)^p
  apply rationalCycle_tsum_tendsto_of_denominator_bound (2*p+1) (G*D) (by linarith)
  · intro r
    have h := resonant_centerProfile_mass_tendsto p hp (rationalCycleReal r) r.1.den
      (Rat.den_pos r.1) (fun m => modeResonant_rat_iff m r.1)
    exact h.const_mul (ψ (rationalCycleReal r))
  · intro M r
    have h := resonant_prefixProfile_mass_upper p hp (rationalCycleReal r) r.1.den M
      (Rat.den_pos r.1) (fun m => modeResonant_rat_iff m r.1)
    have hq : 0 < (r.1.den:ℝ) := by exact_mod_cast Rat.den_pos r.1
    change powerMass p (centeredPrefixProfile M (rationalCycleReal r)) ≤ D/(r.1.den:ℝ)^(2*p+1) at h
    have hmass : 0≤powerMass p (centeredPrefixProfile M (rationalCycleReal r)) :=
      integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    change |ψ (rationalCycleReal r)*powerMass p (centeredPrefixProfile M (rationalCycleReal r))| ≤ _
    rw [abs_mul,abs_of_nonneg hmass]
    calc
      _ ≤ G*(D/(r.1.den:ℝ)^(2*p+1)) := mul_le_mul (hb _) h hmass hG
      _ = _ := by rw [Real.rpow_neg hq.le,div_eq_mul_inv,mul_assoc]

#print axioms actual_prefix_weak_limits_tendsto
end SineSquareTail
