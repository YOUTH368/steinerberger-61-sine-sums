/- SPDX-License-Identifier: MIT -/
import ActualAtomThresholdLocation
import TotientPrefixRate
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Topology
namespace SineSquareTail
open SineGeneralP

theorem actualAtomAboveCount_eq_of_cutoff {p X : ℝ} {K : ℕ}
    (hK : ∀ q : ℕ,0<q → (atomThreshold p X<actualDenominatorMass p (q:ℝ) ↔ q≤K)) :
    (actualAtomAboveCount p X:ℝ)=totientPrefix K := by
  let e : ActualAtomAbove p X ≃ RationalDenPrefix K :=
    { toFun := fun r => ⟨r.1,(hK r.1.1.den (Rat.den_pos r.1.1)).mp r.2⟩
      invFun := fun r => ⟨r.1,(hK r.1.1.den (Rat.den_pos r.1.1)).mpr r.2⟩
      left_inv := by intro r; rfl
      right_inv := by intro r; rfl }
  unfold actualAtomAboveCount
  rw [Nat.card_congr e,rationalDenPrefix_count_eq_totient]

theorem smallAtomMass_eq_of_cutoff {p X : ℝ} {K : ℕ}
    (hK : ∀ q : ℕ,0<q → (atomThreshold p X<actualDenominatorMass p (q:ℝ) ↔ q≤K)) :
    smallAtomMass p X=∑' r : RationalCyclePoint,rationalCycleTailWeight p K r := by
  unfold smallAtomMass
  apply tsum_congr
  intro r
  unfold smallAtomWeight rationalCycleTailWeight
  by_cases h : r.1.den≤K
  · have hh := (hK r.1.den (Rat.den_pos r.1)).mpr h
    rw [if_neg (not_le_of_gt hh),if_neg (not_lt_of_ge h)]
  · have hh := not_lt.mp (mt (hK r.1.den (Rat.den_pos r.1)).mp h)
    rw [if_pos hh,if_pos (not_le.mp h)]

/-- As X→∞, the normalized count of actual circle atoms above the
mass threshold has an explicit classical summatory error O(log X/X). -/
theorem actualAtomAboveCount_explicit_rate {p : ℝ} (hp : 1<p) :
    ∀ᶠ X : ℝ in atTop,
      |(actualAtomAboveCount p X:ℝ)/X^2-3/Real.pi^2|≤
        (2+Real.log (2*X)+15/Real.pi^2)/X := by
  let c := 3/Real.pi^2
  have hc : 0<c := by dsimp [c]; positivity
  filter_upwards [actualAtomThreshold_cutoff_bounded_distance hp,eventually_ge_atTop (4:ℝ)] with X hcut hX
  obtain ⟨K,hK,hnear,hcut⟩ := hcut
  have hX0 : 0<X := by linarith
  have hk0 : 0<(K:ℝ) := by exact_mod_cast hK
  have hk2 : (K:ℝ)≤2*X := by linarith [(abs_le.mp hnear).2]
  have hkplus : (K:ℝ)+X≤(5/2)*X := by linarith [(abs_le.mp hnear).2]
  have hsquare : |(K:ℝ)^2-X^2|≤5*X := by
    rw [show (K:ℝ)^2-X^2=((K:ℝ)-X)*((K:ℝ)+X) by ring,abs_mul,
      abs_of_nonneg (by positivity : 0≤(K:ℝ)+X)]
    calc
      _ ≤ 2*((5/2)*X) := mul_le_mul hnear hkplus (by positivity) (by norm_num)
      _ = _ := by ring
  have hlog : Real.log K≤Real.log (2*X) := Real.log_le_log hk0 hk2
  have hKpos : 1≤(K:ℝ) := by exact_mod_cast (show 1≤K by omega)
  have hlog0 : 0≤Real.log K := Real.log_nonneg hKpos
  have hRate := totientPrefix_explicit_rate hK
  change |totientPrefix K/(K:ℝ)^2-c|≤(2+Real.log K)/(2*(K:ℝ)) at hRate
  have he : totientPrefix K-c*(K:ℝ)^2 = (K:ℝ)^2*(totientPrefix K/(K:ℝ)^2-c) := by
    field_simp [hk0.ne']
  have hRaw : |totientPrefix K-c*(K:ℝ)^2|≤(K:ℝ)*(2+Real.log K)/2 := by
    rw [he,abs_mul,abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (K:ℝ)^2*((2+Real.log K)/(2*(K:ℝ))) := mul_le_mul_of_nonneg_left hRate (sq_nonneg _)
      _ = _ := by field_simp [hk0.ne']
  have hRaw' : |totientPrefix K-c*(K:ℝ)^2|≤X*(2+Real.log (2*X)) := by
    calc
      _ ≤ (K:ℝ)*(2+Real.log K)/2 := hRaw
      _ ≤ (2*X)*(2+Real.log (2*X))/2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul hk2 (by linarith) (by linarith) (by positivity)
      _ = _ := by ring
  rw [actualAtomAboveCount_eq_of_cutoff hcut]
  change |totientPrefix K/X^2-c|≤_
  have hsplit : totientPrefix K/X^2-c =
      (totientPrefix K-c*(K:ℝ)^2+c*((K:ℝ)^2-X^2))/X^2 := by field_simp [hX0.ne'] ; ring
  rw [hsplit,abs_div,abs_of_nonneg (sq_nonneg X)]
  calc
    _ ≤ (|totientPrefix K-c*(K:ℝ)^2|+c*|(K:ℝ)^2-X^2|)/X^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg X)
      have h := abs_add_le (totientPrefix K-c*(K:ℝ)^2) (c*((K:ℝ)^2-X^2))
      rw [abs_mul,abs_of_nonneg hc.le] at h
      exact h
    _ ≤ (X*(2+Real.log (2*X))+c*(5*X))/X^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg X)
      exact add_le_add hRaw' (mul_le_mul_of_nonneg_left hsquare hc.le)
    _ = _ := by unfold c; field_simp [hX0.ne',Real.pi_ne_zero] ; ring

#print axioms actualAtomAboveCount_eq_of_cutoff
#print axioms smallAtomMass_eq_of_cutoff
#print axioms actualAtomAboveCount_explicit_rate
end SineSquareTail
