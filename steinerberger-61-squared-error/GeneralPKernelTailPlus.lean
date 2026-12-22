/- SPDX-License-Identifier: MIT -/
import GeneralPKernelProfile
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
set_option warningAsError true
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace SineGeneralP

theorem powerMass_nonneg (p : ℝ) (F : ℝ → ℝ) : 0 ≤ powerMass p F :=
  integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _

theorem kernel_denominator_mass_upper {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (K : ℝ → ℝ) (hK : MemLp K (ENNReal.ofReal p) volume) :
    powerMass p (denomProfile q K) ≤ ((2*Real.pi/9)*‖hK.toLp K‖)^p / q^(2*p+1) := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  let C := ‖hK.toLp K‖
  let f := kernelFamily K hK
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hf (k : ℕ) : ‖f k‖ ≤ C :=
    dilatedLp_norm_le hp0 K hK (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hbridge : powerMass p (fun x => q^2*denomProfile q K (q⁻¹*x)) = ‖scaledProfile q f‖^p := by
    rw [lp_norm_powerMass hp0]
    unfold powerMass
    apply integral_congr_ae
    filter_upwards [scaledKernelProfile_ae hp0 K hK hq] with x hx
    rw [hx]
  rw [rescaled_powerMass p hq0] at hbridge
  have hNorm := (profile_error f (norm_nonneg _) hq hf).2.1
  have hPow := Real.rpow_le_rpow (norm_nonneg _) hNorm (by linarith : 0 ≤ p)
  change powerMass p (denomProfile q K) ≤ ((2*Real.pi/9)*C)^p/q^(2*p+1)
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hq0 _)).2
  rw [mul_comm, hbridge]
  exact hPow

/-- Elementary tail estimate for the real power series. -/
theorem denominator_power_tail {s : ℝ} (hs : 1 < s) {Q : ℕ} (hQ : 0 < Q) :
    Summable (fun k : ℕ => ((k+Q+1:ℕ):ℝ)^(-s)) ∧
      (∑' k : ℕ, ((k+Q+1:ℕ):ℝ)^(-s)) ≤ (Q:ℝ)^(1-s)/(s-1) := by
  have hQ0 : (0:ℝ) < Q := by exact_mod_cast hQ
  have hsum := (Real.summable_nat_rpow (p := -s)).mpr (by linarith)
  have hsum' : Summable (fun k : ℕ => ((k+Q+1:ℕ):ℝ)^(-s)) := by
    simpa only [Nat.add_assoc] using (summable_nat_add_iff (Q+1)).2 hsum
  refine ⟨hsum',?_⟩
  have ha : AntitoneOn (fun x : ℝ => x^(-s)) (Ici (Q:ℝ)) :=
    (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (r := -s) (by linarith)).mono
      (fun _ hx => hQ0.trans_le hx)
  have hi : IntegrableOn (fun x : ℝ => x^(-s)) (Ioi (Q:ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hQ0
  have h := AntitoneOn.tsum_comp_add_le_integral Q ha hi
    (fun _ hx => Real.rpow_nonneg (hQ0.trans hx).le _)
  rw [integral_Ioi_rpow_of_lt (by linarith : -s < -1) hQ0] at h
  rw [show -s+1=1-s by ring] at h
  rw [show -(Q:ℝ)^(1-s)/(1-s)=(Q:ℝ)^(1-s)/(s-1) by
    field_simp [show 1-s ≠ 0 by linarith,show s-1 ≠ 0 by linarith]
    ring] at h
  exact h

private theorem mul_div_rpow {q A r : ℝ} (hq : 0 < q) :
    q*(A/q^(r+1))=A*q^(-r) := by
  rw [Real.rpow_add hq,Real.rpow_one,Real.rpow_neg hq.le]
  field_simp [(Real.rpow_pos_of_pos hq r).ne',hq.ne']

/-- Total mass of reduced rational denominator tails, using the elementary
upper bound φ(q)≤q. -/
theorem kernel_totient_tail_upper {p : ℝ} (hp : 1 ≤ p) {Q : ℕ} (hQ : 0 < Q)
    (K : ℝ → ℝ) (hK : MemLp K (ENNReal.ofReal p) volume) :
    let C := ‖hK.toLp K‖
    let A := ((2*Real.pi/9)*C)^p
    let M (k : ℕ) := (Nat.totient (k+Q+1):ℝ)*powerMass p (denomProfile ((k+Q+1:ℕ):ℝ) K)
    Summable M ∧ (∑' k,M k) ≤ A*((Q:ℝ)^(1-2*p)/(2*p-1)) := by
  dsimp only
  let C := ‖hK.toLp K‖
  let A := ((2*Real.pi/9)*C)^p
  let q (k : ℕ) := ((k+Q+1:ℕ):ℝ)
  let M (k : ℕ) := (Nat.totient (k+Q+1):ℝ)*powerMass p (denomProfile (q k) K)
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hA : 0 ≤ A := Real.rpow_nonneg (mul_nonneg (by positivity) hC) _
  have hq1 (k : ℕ) : 1 ≤ q k := by dsimp [q]; exact_mod_cast (show 1 ≤ k+Q+1 by omega)
  have hbound (k : ℕ) : 0 ≤ M k ∧ M k ≤ A*(q k)^(-(2*p)) := by
    have hφ : (Nat.totient (k+Q+1):ℝ) ≤ q k := by dsimp [q]; exact_mod_cast Nat.totient_le _
    have hB := kernel_denominator_mass_upper hp (hq1 k) K hK
    have hB0 := powerMass_nonneg p (denomProfile (q k) K)
    unfold M
    constructor
    · exact mul_nonneg (Nat.cast_nonneg _) hB0
    · calc
        _ ≤ q k * powerMass p (denomProfile (q k) K) :=
          mul_le_mul_of_nonneg_right hφ hB0
        _ ≤ q k*(A/(q k)^(2*p+1)) :=
          mul_le_mul_of_nonneg_left hB (by linarith [hq1 k])
        _ = _ := mul_div_rpow (by linarith [hq1 k])
  have ht := denominator_power_tail (show 1 < 2*p by linarith) hQ
  have hmaj := ht.1.mul_left A
  have hm : Summable M := hmaj.of_nonneg_of_le (fun k => (hbound k).1) (fun k => (hbound k).2)
  refine ⟨hm,?_⟩
  change (∑' k,M k) ≤ A*((Q:ℝ)^(1-2*p)/(2*p-1))
  calc
    _ ≤ ∑' k : ℕ, A*(q k)^(-(2*p)) := hm.tsum_le_tsum (fun k => (hbound k).2) hmaj
    _ = A*(∑' k : ℕ, (q k)^(-(2*p))) := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left ht.2 hA

/-- Summable error in approximating the total mass of a denominator tail by
its leading totient-weighted power law. -/
theorem kernel_totient_tail_error {p : ℝ} (hp : 1 ≤ p) {Q : ℕ} (hQ : 0 < Q)
    (K : ℝ → ℝ) (hK : MemLp K (ENNReal.ofReal p) volume) :
    let C := ‖hK.toLp K‖
    let M := p*((2*Real.pi/9)*C)^(p-1)*(Real.pi^3*C/270)
    let κ := powerMass p (limitingKernelProfile K)
    let E (k : ℕ) := (Nat.totient (k+Q+1):ℝ) *
      |powerMass p (denomProfile ((k+Q+1:ℕ):ℝ) K)-κ/((k+Q+1:ℕ):ℝ)^(2*p+1)|
    Summable E ∧ (∑' k,E k) ≤ M*((Q:ℝ)^(1-(2*p+2))/(2*p+1)) := by
  dsimp only
  let C := ‖hK.toLp K‖
  let M := p*((2*Real.pi/9)*C)^(p-1)*(Real.pi^3*C/270)
  let κ := powerMass p (limitingKernelProfile K)
  let q (k : ℕ) := ((k+Q+1:ℕ):ℝ)
  let E (k : ℕ) := (Nat.totient (k+Q+1):ℝ) *
    |powerMass p (denomProfile (q k) K)-κ/(q k)^(2*p+1)|
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hq1 (k : ℕ) : 1 ≤ q k := by dsimp [q]; exact_mod_cast (show 1 ≤ k+Q+1 by omega)
  have hb (k : ℕ) : 0 ≤ E k ∧ E k ≤ M*(q k)^(-(2*p+2)) := by
    have hφ : (Nat.totient (k+Q+1):ℝ) ≤ q k := by dsimp [q]; exact_mod_cast Nat.totient_le _
    have h := kernel_denominator_mass_unscaled_error hp (hq1 k) K hK
    change |powerMass p (denomProfile (q k) K)-κ/(q k)^(2*p+1)| ≤ M/(q k)^(2*p+3) at h
    constructor
    · unfold E; positivity
    · unfold E
      calc
        _ ≤ q k*|powerMass p (denomProfile (q k) K)-κ/(q k)^(2*p+1)| :=
          mul_le_mul_of_nonneg_right hφ (abs_nonneg _)
        _ ≤ q k*(M/(q k)^(2*p+3)) := mul_le_mul_of_nonneg_left h (by linarith [hq1 k])
        _ = _ := by rw [show 2*p+3=(2*p+2)+1 by ring]; exact mul_div_rpow (by linarith [hq1 k])
  have ht := denominator_power_tail (show 1 < 2*p+2 by linarith) hQ
  have hmaj := ht.1.mul_left M
  have he : Summable E := hmaj.of_nonneg_of_le (fun k => (hb k).1) (fun k => (hb k).2)
  refine ⟨he,?_⟩
  change (∑' k,E k) ≤ M*((Q:ℝ)^(1-(2*p+2))/(2*p+1))
  calc
    _ ≤ ∑' k : ℕ,M*(q k)^(-(2*p+2)) := he.tsum_le_tsum (fun k => (hb k).2) hmaj
    _ = M*(∑' k : ℕ,(q k)^(-(2*p+2))) := tsum_mul_left
    _ ≤ _ := by rw [show 2*p+1=2*p+2-1 by ring]; exact mul_le_mul_of_nonneg_left ht.2 hM

#print axioms kernel_totient_tail_error
#print axioms kernel_denominator_mass_upper
#print axioms denominator_power_tail
#print axioms kernel_totient_tail_upper
end SineGeneralP
