/- SPDX-License-Identifier: MIT -/
import TotientPowerAsymptotic
import ActualPDenominatorPlus
set_option warningAsError true
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal Topology
namespace SineGeneralP
open SineSquareTail

def actualRationalTailMass (p : ℝ) (Q : ℕ) : ℝ :=
  ∑' k : ℕ,(Nat.totient (k+Q+1):ℝ)*actualDenominatorMass p ((k+Q+1:ℕ):ℝ)

def actualDenominatorErrorConst (p : ℝ) (hp : 1<p) : ℝ :=
  let C := ‖(cosTailErrorProfile_memLp p hp).toLp cosTailErrorProfile‖
  p*((2*Real.pi/9)*C)^(p-1)*(Real.pi^3*C/270)

theorem actualRationalTail_mass_error {p : ℝ} (hp : 1<p) {Q : ℕ} (hQ : 0<Q) :
    |actualRationalTailMass p Q-actualLimitingMass p*totientPowerTail (2*p) Q| ≤
      actualDenominatorErrorConst p hp*((Q:ℝ)^(-(2*p+1))/(2*p+1)) := by
  let A (k : ℕ) := (Nat.totient (k+Q+1):ℝ)*actualDenominatorMass p ((k+Q+1:ℕ):ℝ)
  let B (k : ℕ) := (Nat.totient (k+Q+1):ℝ)*
    (actualLimitingMass p/((k+Q+1:ℕ):ℝ)^(2*p+1))
  let E (k : ℕ) := (Nat.totient (k+Q+1):ℝ)*
    |actualDenominatorMass p ((k+Q+1:ℕ):ℝ)-actualLimitingMass p/((k+Q+1:ℕ):ℝ)^(2*p+1)|
  have hA : Summable A :=
    (kernel_totient_tail_upper hp.le hQ _ (cosTailErrorProfile_memLp p hp)).1
  have hE := kernel_totient_tail_error hp.le hQ cosTailErrorProfile (cosTailErrorProfile_memLp p hp)
  have hEsum : Summable E := hE.1
  have he (k : ℕ) : ‖A k-B k‖=E k := by
    unfold A B E
    rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  have hD : Summable (fun k => A k-B k) := by
    apply Summable.of_norm
    simpa only [he] using hEsum
  have hB : Summable B := by
    have hh := hA.sub hD
    simpa only [sub_sub_cancel] using hh
  have hbe (k : ℕ) : B k=actualLimitingMass p*
    ((Nat.totient (k+Q+1):ℝ)*((k+Q+1:ℕ):ℝ)^(-(2*p+1))) := by
    unfold B
    rw [Real.rpow_neg (Nat.cast_nonneg _)]
    ring
  have hBval : (∑' k,B k)=actualLimitingMass p*totientPowerTail (2*p) Q := by
    simp_rw [hbe,tsum_mul_left,totientPowerTail_shifted]
  change |(∑' k,A k)-actualLimitingMass p*totientPowerTail (2*p) Q|≤_
  rw [← hBval,← hA.tsum_sub hB,← Real.norm_eq_abs]
  have h := norm_tsum_le_tsum_norm (f:=fun k => A k-B k) (by simpa only [he] using hEsum)
  simp_rw [he] at h
  refine h.trans ?_
  change (∑' k,E k)≤_
  have hbound := hE.2
  change (∑' k,E k)≤actualDenominatorErrorConst p hp*((Q:ℝ)^(1-(2*p+2))/(2*p+1)) at hbound
  simpa only [show 1-(2*p+2)=-(2*p+1) by ring] using hbound

/-- Sharp total mass of all rational atoms with reduced denominator strictly above Q. -/
theorem actualRationalTailMass_sharp_limit {p : ℝ} (hp : 1<p) :
    Tendsto (fun Q : ℕ => (Q:ℝ)^(2*p-1)*actualRationalTailMass p Q) atTop
      (𝓝 (actualLimitingMass p*6/(Real.pi^2*(2*p-1)))) := by
  let κ := actualLimitingMass p
  let M := actualDenominatorErrorConst p hp
  let A (Q : ℕ) := (Q:ℝ)^(2*p-1)*actualRationalTailMass p Q
  let B (Q : ℕ) := κ*((Q:ℝ)^(2*p-1)*totientPowerTail (2*p) Q)
  have hB : Tendsto B atTop (𝓝 (κ*6/(Real.pi^2*(2*p-1)))) := by
    have h := (totientPowerTail_sharp_limit (s:=2*p) (by linarith)).const_mul κ
    simpa only [B,mul_div_assoc'] using h
  have herr : ∀ᶠ Q : ℕ in atTop, ‖A Q-B Q‖ ≤ (M/(2*p+1))*(Q:ℝ)^(-2:ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with Q hQ
    have hQ0 : 0<(Q:ℝ) := by exact_mod_cast hQ
    have h := actualRationalTail_mass_error hp hQ
    change |actualRationalTailMass p Q-κ*totientPowerTail (2*p) Q|≤M*((Q:ℝ)^(-(2*p+1))/(2*p+1)) at h
    rw [Real.norm_eq_abs]
    have he : A Q-B Q=(Q:ℝ)^(2*p-1)*(actualRationalTailMass p Q-κ*totientPowerTail (2*p) Q) := by
      dsimp [A,B]; ring
    rw [he,abs_mul,abs_of_nonneg (Real.rpow_nonneg hQ0.le _)]
    calc
      _ ≤ (Q:ℝ)^(2*p-1)*(M*((Q:ℝ)^(-(2*p+1))/(2*p+1))) :=
        mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hQ0.le _)
      _ = _ := by
        have he' : (Q:ℝ)^(2*p-1)*(Q:ℝ)^(-(2*p+1))=(Q:ℝ)^(-2:ℝ) := by
          rw [← Real.rpow_add hQ0,show 2*p-1+(-(2*p+1))=(-2:ℝ) by ring]
        rw [show (Q:ℝ)^(2*p-1)*(M*((Q:ℝ)^(-(2*p+1))/(2*p+1))) =
            (M/(2*p+1))*((Q:ℝ)^(2*p-1)*(Q:ℝ)^(-(2*p+1))) by ring,he']
  have hzero := ((tendsto_rpow_neg_atTop (y:=2) (by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul (M/(2*p+1))
  rw [mul_zero] at hzero
  have hdiff := squeeze_zero_norm' herr hzero
  have h := hB.add hdiff
  rw [add_zero] at h
  have he : (fun Q : ℕ => B Q+(A Q-B Q))=A := by funext Q; ring
  rw [he] at h
  exact h

#print axioms actualRationalTail_mass_error
#print axioms actualRationalTailMass_sharp_limit
end SineGeneralP
