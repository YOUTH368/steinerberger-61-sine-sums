/- SPDX-License-Identifier: MIT -/
import ActualAtomThresholdLocation
import ThresholdPowerShift
import ActualPRationalTailErrorCombined
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Topology
namespace SineSquareTail
open SineGeneralP

private theorem smallAtomMass_eq_of_cutoff_massRate {p X : ℝ} {K : ℕ}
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

theorem threshold_scaled_power_bound {β X k : ℝ} (hβ : 0<β)
    (hX : 0<X) (hk : 0<k) (hhalf : X/2≤k) :
    X^β*k^(-(β+1))≤2^(β+1)/X ∧ X^β*k^(-(β+2))≤2^(β+2)/X^2 := by
  have hratio : 0<X/k := div_pos hX hk
  have hratio2 : X/k≤2 := (div_le_iff₀ hk).2 (by linarith)
  have hpow := Real.rpow_le_rpow hratio.le hratio2 hβ.le
  have hinv : k⁻¹≤2/X := by
    rw [← one_div]
    exact (div_le_div_iff₀ hk hX).2 (by linarith)
  have hsq : k⁻¹^2≤(2/X)^2 := by nlinarith [mul_le_mul hinv hinv (by positivity) (by positivity)]
  have e1 : X^β*k^(-(β+1))=(X/k)^β*k⁻¹ := by
    rw [show -(β+1)=-β+(-1) by ring,Real.rpow_add hk,
      Real.rpow_neg_one,Real.rpow_neg hk.le,Real.div_rpow hX.le hk.le]
    rw [div_eq_mul_inv]; ring
  have e2 : X^β*k^(-(β+2))=(X/k)^β*(k⁻¹)^2 := by
    rw [show -(β+2)=-β+(-2) by ring,Real.rpow_add hk,
      Real.rpow_neg hk.le,Real.rpow_neg hk.le,Real.rpow_two,Real.div_rpow hX.le hk.le]
    rw [div_eq_mul_inv,inv_pow]; ring
  constructor
  · rw [e1]
    calc
      _ ≤ 2^β*(2/X) := mul_le_mul hpow hinv (by positivity) (by positivity)
      _ = _ := by rw [Real.rpow_add (by norm_num : 0<(2:ℝ)),Real.rpow_one]; ring
  · rw [e2]
    calc
      _ ≤ 2^β*(2/X)^2 := mul_le_mul hpow hsq (by positivity) (by positivity)
      _ = _ := by rw [Real.rpow_add (by norm_num : 0<(2:ℝ)),Real.rpow_two]; ring

/-- The normalized complementary small-atom mass has an explicit O(log X/X)
bound. Constants are intentionally nonoptimal. -/
theorem smallAtomMass_explicit_rate {p : ℝ} (hp : 1<p) :
    let β := 2*p-1
    let κ := actualLimitingMass p
    let M := actualDenominatorErrorConst p hp
    let c := κ*6/(Real.pi^2*β)
    ∀ᶠ X : ℝ in atTop,
      |X^β*smallAtomMass p X-c|≤
        κ*2^(β+1)/X*(2+Real.log (2*X)+2/β)+
        M*2^(β+2)/((β+2)*X^2)+c*2*β*2^(β+1)/X := by
  dsimp only
  let β := 2*p-1
  let κ := actualLimitingMass p
  let M := actualDenominatorErrorConst p hp
  let c := κ*6/(Real.pi^2*β)
  have hβ : 0<β := by dsimp [β]; linarith
  have hκ : 0<κ := actual_limiting_mass_pos hp
  have hc : 0<c := by dsimp [c]; positivity
  have hM : 0≤M := by
    have h := scaledAtomMass_abs_error hp (q:=1) (by norm_num)
    have hh := (abs_nonneg _).trans h
    simpa only [one_pow,div_one] using hh
  filter_upwards [actualAtomThreshold_cutoff_bounded_distance hp,eventually_ge_atTop (4:ℝ)] with X hcut hX
  obtain ⟨K,hK,hnear,hcut⟩ := hcut
  have hX0 : 0<X := by linarith
  let k : ℝ := K
  have hk : 0<k := by dsimp [k]; exact_mod_cast hK
  have hkhalf : X/2≤k := by dsimp [k]; linarith [(abs_le.mp hnear).1]
  have hk2 : k≤2*X := by dsimp [k]; linarith [(abs_le.mp hnear).2]
  have hK1 : 1≤k := by dsimp [k]; exact_mod_cast (show 1≤K by omega)
  have hlog := Real.log_le_log hk hk2
  have hlog0 := Real.log_nonneg hK1
  have hpow := threshold_scaled_power_bound hβ hX0 hk hkhalf
  let T := ∑' r : RationalCyclePoint,rationalCycleTailWeight p K r
  have hTail := rationalCycleTail_explicit_error hp hK
  have hTail' : |T-c*k^(-β)|≤κ*k^(-(β+1))*(2+Real.log k+2/β)+
      M*(k^(-(β+2))/(β+2)) := by
    dsimp [T,c,k,κ,M,β]
    convert hTail using 3 <;> ring
  have hscaled : X^β*|T-c*k^(-β)| ≤
      κ*2^(β+1)/X*(2+Real.log (2*X)+2/β)+M*2^(β+2)/((β+2)*X^2) := by
    calc
      _ ≤ X^β*(κ*k^(-(β+1))*(2+Real.log k+2/β)+
          M*(k^(-(β+2))/(β+2))) :=
        mul_le_mul_of_nonneg_left hTail' (Real.rpow_nonneg hX0.le _)
      _ = κ*(X^β*k^(-(β+1)))*(2+Real.log k+2/β)+
          M*(X^β*k^(-(β+2)))/(β+2) := by ring
      _ ≤ κ*(2^(β+1)/X)*(2+Real.log (2*X)+2/β)+
          M*(2^(β+2)/X^2)/(β+2) := by
        apply add_le_add
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hpow.1 hκ.le) (by linarith)
            (by positivity) (by positivity)
        · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow.2 hM) (by positivity)
      _ = _ := by
        have heq : M*(2^(β+2)/X^2)/(β+2)=M*2^(β+2)/((β+2)*X^2) := by
          rw [← mul_div_assoc,div_div,mul_comm (X^2) (β+2)]
        rw [heq]
        ring
  have hratio : k/X∈Icc (1/2:ℝ) 2 := ⟨(le_div_iff₀ hX0).2 (by linarith),
      (div_le_iff₀ hX0).2 hk2⟩
  have hshift := inverse_power_shift_bound hβ hratio
  have hratpow : (k/X)^(-β)=X^β*k^(-β) := by
    rw [Real.div_rpow hk.le hX0.le,Real.rpow_neg hX0.le,div_inv_eq_mul,mul_comm]
  have hratabs : |k/X-1|=|k-X|/X := by
    rw [show k/X-1=(k-X)/X by field_simp [hX0.ne'],abs_div,abs_of_pos hX0]
  have hshift' : |X^β*k^(-β)-1|≤β*2^(β+1)*(2/X) := by
    rw [hratpow,hratabs] at hshift
    exact hshift.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hnear hX0.le) (by positivity))
  rw [smallAtomMass_eq_of_cutoff_massRate hcut]
  change |X^β*T-c|≤_
  have he : X^β*T-c=X^β*(T-c*k^(-β))+c*(X^β*k^(-β)-1) := by ring
  rw [he]
  calc
    _ ≤ X^β*|T-c*k^(-β)|+c*|X^β*k^(-β)-1| := by
      simpa only [abs_mul,abs_of_nonneg (Real.rpow_nonneg hX0.le β),abs_of_nonneg hc.le] using
        abs_add_le (X^β*(T-c*k^(-β))) (c*(X^β*k^(-β)-1))
    _ ≤ _ := by
      have hh := add_le_add hscaled (mul_le_mul_of_nonneg_left hshift' hc.le)
      exact hh.trans_eq (by ring)

#print axioms threshold_scaled_power_bound
#print axioms smallAtomMass_explicit_rate
end SineSquareTail
