/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticTruncatedCorrection
import PhaseThreeFiniteExcess
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace NormalizedQuarticGap
open SineResonance SineSquareTail Stein61Rate SingleModeSuperquadratic

def truncatedD3 (M q a:ℕ) : ℝ :=
    2*∑ k∈range M,truncatedBTerm M q k*phaseSeven (((k+1)*a:ℕ)*Real.pi/(q:ℝ))

theorem truncatedD3_q2 (M a : ℕ) (ha:Nat.Coprime 2 a) :
    truncatedD3 M 2 a= -truncatedB M 2 := by
  change phaseThreeWeighted (range M) (truncatedBTerm M 2) 2 a = -weightedBase (range M) (truncatedBTerm M 2)
  apply phaseThreeWeighted_q2
  intro k hk
  by_cases h : 2∣k+1
  · exact Or.inl (by simp [truncatedBTerm,h])
  · have hn : ¬2∣(k+1)*a := fun hh=>h (ha.dvd_mul_right.mp hh)
    exact Or.inr (by simpa only [Nat.cast_ofNat] using sin_rational_nonzero 2 _ (by decide) hn)

theorem truncatedD3_q3 (M a : ℕ) (ha:Nat.Coprime 3 a) :
    truncatedD3 M 3 a=truncatedB M 3 := by
  change phaseThreeWeighted (range M) (truncatedBTerm M 3) 3 a = weightedBase (range M) (truncatedBTerm M 3)
  apply phaseThreeWeighted_q3
  intro k hk
  by_cases h : 3∣k+1
  · exact Or.inl (by simp [truncatedBTerm,h])
  · have hn : ¬3∣(k+1)*a := fun hh=>h (ha.dvd_mul_right.mp hh)
    exact Or.inr (by simpa only [Nat.cast_ofNat] using sin_rational_nonzero 3 _ (by decide) hn)

theorem truncatedD3_abs_bound_of_phase (M q a:ℕ) (hq:0<q) (P:ℝ)
    (hP:∀ k:ℕ,|phaseSeven (((k+1)*a:ℕ)*Real.pi/(q:ℝ))|≤P) :
    |truncatedD3 M q a|≤P*truncatedB M q :=
  phaseThreeWeighted_abs_bound (range M) (truncatedBTerm M q) q a P
    (fun k _=>(truncatedBTerm_bounds M q k hq).1) (fun k _=>hP k)

def phaseThreeExcess (M q : ℕ) : ℝ :=
  if q = 5 then truncatedB M q else if 9 ≤ q then 6*truncatedB M q else 0

theorem phaseThreeExcess_nonneg (M q : ℕ) (hq:0<q) : 0≤phaseThreeExcess M q :=
  phaseThreeExcessWeight_nonneg (truncatedB M q) q (truncatedB_nonneg M q hq)

theorem truncatedD3_abs_le_excess (M q a : ℕ) (hq:0<q) (ha:Nat.Coprime q a) :
    |truncatedD3 M q a|≤truncatedB M q+phaseThreeExcess M q := by
  change |phaseThreeWeighted (range M) (truncatedBTerm M q) q a|≤
     weightedBase (range M) (truncatedBTerm M q)+
       phaseThreeExcessWeight (weightedBase (range M) (truncatedBTerm M q)) q
  apply phaseThreeWeighted_abs_le_excess _ _ _ _ hq
    (fun k _=>(truncatedBTerm_bounds M q k hq).1)
  · rintro rfl k hk
    simp [truncatedBTerm]
  · rintro rfl k hk
    by_cases h : 2∣k+1
    · exact Or.inl (by simp [truncatedBTerm,h])
    · have hn : ¬2∣(k+1)*a := fun hh=>h (ha.dvd_mul_right.mp hh)
      exact Or.inr (by simpa only [Nat.cast_ofNat] using sin_rational_nonzero 2 _ (by decide) hn)
  · rintro rfl k hk
    by_cases h : 3∣k+1
    · exact Or.inl (by simp [truncatedBTerm,h])
    · have hn : ¬3∣(k+1)*a := fun hh=>h (ha.dvd_mul_right.mp hh)
      exact Or.inr (by simpa only [Nat.cast_ofNat] using sin_rational_nonzero 3 _ (by decide) hn)

end NormalizedQuarticGap
#print axioms NormalizedQuarticGap.truncatedD3_abs_le_excess
#print axioms NormalizedQuarticGap.phaseThreeExcess_nonneg
#print axioms NormalizedQuarticGap.truncatedD3_q2
#print axioms NormalizedQuarticGap.truncatedD3_q3
#print axioms NormalizedQuarticGap.truncatedD3_abs_bound_of_phase
