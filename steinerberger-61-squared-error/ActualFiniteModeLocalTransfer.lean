/- SPDX-License-Identifier: MIT -/
import ActualFiniteRationalPhase
import FiniteModeScalarMomentTransfer
import SharpPairPointwise
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter Finset
open scoped Topology BigOperators
namespace SineResonance
open SineSquareTail Stein61Rate Stein61 Stein61Fourier SingleModeSuperquadratic

def finiteModeProfile (S : Finset ℕ) (b : ℕ→ℝ) (Q h : ℕ) (y : ℝ) : ℝ :=
  ∑ m∈S,b m*modeMicroscopicProfile Q h m y
def finiteModeCorrection (S : Finset ℕ) (b : ℕ→ℝ) (Q h j : ℕ) (y : ℝ) : ℝ :=
  ∑ m∈S,b m*modeMicroscopicCorrection Q h j m y
def finiteModeScalar (S : Finset ℕ) (b : ℕ→ℝ) (Q h j k : ℕ) (y : ℝ) : ℝ :=
  ∑ m∈S,b m*cosTailError (Q*k+j) ((m:ℝ)*((h:ℝ)/(Q:ℝ)+y/((Q*k+j:ℕ):ℝ)))

def finiteModeCoeffMass (S : Finset ℕ) (b : ℕ→ℝ) : ℝ := ∑ m∈S,|b m|
def finiteModeEnvelopeConst (S : Finset ℕ) (b : ℕ→ℝ) (p : ℝ) : ℝ :=
  (finiteModeCoeffMass S b)^p+(finiteModeCoeffMass S b)^(p-1)
def finiteModeUniformConst (S : Finset ℕ) (b : ℕ→ℝ) (Q : ℕ) : ℝ :=
  (1+Real.pi^2/24+2*(Q:ℝ))*finiteModeCoeffMass S b+1

theorem finiteModeCoeffMass_nonneg (S : Finset ℕ) (b : ℕ→ℝ) : 0≤finiteModeCoeffMass S b :=
  Finset.sum_nonneg fun _ _=>abs_nonneg _
theorem finiteModeEnvelopeConst_nonneg (S : Finset ℕ) (b : ℕ→ℝ) (p : ℝ) :
    0≤finiteModeEnvelopeConst S b p := by
  unfold finiteModeEnvelopeConst
  exact add_nonneg (Real.rpow_nonneg (finiteModeCoeffMass_nonneg S b) _) (Real.rpow_nonneg (finiteModeCoeffMass_nonneg S b) _)

theorem finiteModeUniformConst_pos (S : Finset ℕ) (b : ℕ→ℝ) (Q : ℕ) :
    0<finiteModeUniformConst S b Q := by
  unfold finiteModeUniformConst
  have h := finiteModeCoeffMass_nonneg S b
  positivity

theorem weighted_finset_power_bound (S : Finset ℕ) (b f : ℕ→ℝ) (p E : ℝ) (hp : 0<p) (hE : 0≤E)
    (hf : ∀ m∈S, |f m|^p≤E) :
    |∑ m∈S,b m*f m|^p≤(finiteModeCoeffMass S b)^p*E := by
  have hRoot : 0≤E^(1/p) := Real.rpow_nonneg hE _
  have hpow : (E^(1/p))^p=E := by rw [←Real.rpow_mul hE,one_div_mul_cancel hp.ne',Real.rpow_one]
  have hab (m : ℕ) (hm : m∈S) : |f m|≤E^(1/p) := by
    apply (Real.rpow_le_rpow_iff (abs_nonneg _) hRoot hp).mp
    rw [hpow]
    exact hf m hm
  have hAbs : |∑ m∈S,b m*f m|≤finiteModeCoeffMass S b*E^(1/p) := by
    calc
      _ ≤ ∑ m∈S,|b m*f m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m∈S,|b m| *E^(1/p) := by
        apply Finset.sum_le_sum
        intro m hm
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hab m hm) (abs_nonneg _)
      _ = _ := by rw [←Finset.sum_mul]; rfl
  have h := Real.rpow_le_rpow (abs_nonneg _) hAbs hp.le
  rwa [Real.mul_rpow (finiteModeCoeffMass_nonneg S b) hRoot,hpow] at h

theorem finiteModeProfile_power_envelope (S : Finset ℕ) (b : ℕ→ℝ) (Q h : ℕ)
    (p y : ℝ) (hp : 1<p) (hy : y≠0) (hm : ∀ m∈S,0<m) :
    |finiteModeProfile S b Q h y|^p≤(finiteModeCoeffMass S b)^p*localLpEnvelope p y := by
  unfold finiteModeProfile
  apply weighted_finset_power_bound S b _ p _ (by linarith) (localLpEnvelope_nonneg p y (by linarith))
  intro m hm'
  unfold modeMicroscopicProfile
  by_cases hres : (m*h)%Q=0
  · rw [if_pos hres]
    have hmR : 0<(m:ℝ) := by exact_mod_cast hm m hm'
    have hm1 : 1≤(m:ℝ) := by exact_mod_cast hm m hm'
    have hW := cosTailErrorProfile_power_bound p (by linarith) ((m:ℝ)*y) (mul_ne_zero hmR.ne' hy)
    exact hW.trans (localLpEnvelope_antitone_abs p _ y hp hy (by
      rw [abs_mul,abs_of_pos hmR]
      exact le_mul_of_one_le_left (abs_nonneg _) hm1))
  · rw [if_neg hres,abs_zero,Real.zero_rpow (by linarith)]
    exact localLpEnvelope_nonneg p y (by linarith)

theorem finiteModeProfile_measurable (S : Finset ℕ) (b : ℕ→ℝ) (Q h : ℕ) :
    Measurable (finiteModeProfile S b Q h) := by
  unfold finiteModeProfile
  apply Finset.measurable_sum
  intro m hm
  apply measurable_const.mul
  unfold modeMicroscopicProfile
  split_ifs
  · exact cosTailErrorProfile_measurable.comp (by fun_prop)
  · exact measurable_const

theorem finiteModeScalar_measurable (S : Finset ℕ) (b : ℕ→ℝ) (Q h j k : ℕ) :
    Measurable (finiteModeScalar S b Q h j k) := by
  unfold finiteModeScalar
  apply Finset.measurable_sum
  intro m hm
  apply measurable_const.mul
  unfold cosTailError Stein61.cosHarmonic
  fun_prop

/-- For a nonzero residue r<Q, the rational circle gap is at least 1/Q. -/
theorem rationalResidue_gap_lower (Q r : ℕ) (hQ : 0<Q) (hr : 0<r) (hrQ : r<Q) :
    1/(Q:ℝ)≤circleGap ((r:ℝ)/(Q:ℝ)) := by
  have hQ' : 0<(Q:ℝ) := by exact_mod_cast hQ
  have hr' : 1≤(r:ℝ) := by exact_mod_cast hr
  have hrQ' : (r:ℝ)+1≤Q := by exact_mod_cast (show r+1≤Q by omega)
  obtain ⟨k,hk⟩ := circleGap_nearest_int ((r:ℝ)/(Q:ℝ))
  rw [hk]
  by_cases hk0 : k≤0
  · have hk' : (k:ℝ)≤0 := by exact_mod_cast hk0
    rw [le_abs]
    left
    have h := (div_le_div_of_nonneg_right hr' hQ'.le)
    linarith
  · have hk' : 1≤(k:ℝ) := by exact_mod_cast (show 1≤k by omega)
    rw [le_abs]
    right
    have h : (r:ℝ)/(Q:ℝ)+1/(Q:ℝ)≤1 := by rw [←add_div]; exact (div_le_one hQ').2 hrQ'
    linarith

/-- Local uniform scalar correction over an actual separated rational
microscopic cell, with explicit width constraint for every frequency. -/
theorem actual_mode_uniform_correction (Q h m n : ℕ) (hQ : 0<Q) (hm : 0<m) (hn : 2≤n)
    (δ y : ℝ) (_hδ : 0<δ) (hw : |y|≤(n:ℝ)*δ) (hy : y≠0)
    (hsmall : (m:ℝ)*δ≤1/(2*(Q:ℝ))) :
    |cosTailError n ((m:ℝ)*((h:ℝ)/(Q:ℝ)+y/(n:ℝ)))-modeMicroscopicProfile Q h m y|≤
      (1+Real.pi^2/24+2*(Q:ℝ))/(n:ℝ) := by
  have hQ' : 0<(Q:ℝ) := by positivity
  have hQ1 : 1≤(Q:ℝ) := by exact_mod_cast hQ
  have hm' : 0<(m:ℝ) := by positivity
  have hn' : 0<(n:ℝ) := by positivity
  have hW : |(m:ℝ)*y/(n:ℝ)|≤(m:ℝ)*δ := by
    rw [abs_div,abs_of_pos hn',abs_mul,abs_of_pos hm']
    apply (div_le_iff₀ hn').2
    simpa only [mul_assoc,mul_comm δ] using mul_le_mul_of_nonneg_left hw hm'.le
  rw [mode_shift_mod n Q h m hQ]
  unfold modeMicroscopicProfile
  by_cases hr : (m*h)%Q=0
  · rw [if_pos hr,hr,Nat.cast_zero,zero_div,zero_add,←mul_div_assoc]
    have hW' : |(m:ℝ)*y|/(n:ℝ)≤1/2 := by
      rw [abs_div,abs_of_pos hn'] at hW 
      exact hW.trans (hsmall.trans (one_div_le_one_div_of_le (by norm_num) (by linarith)))
    have h := SuperquadraticMidpointActual.cosineTailError_uniform_midpoint n (by omega) ((m:ℝ)*y) (mul_ne_zero hm'.ne' hy) hW'
    exact h.trans (div_le_div_of_nonneg_right (by linarith) hn'.le)
  · rw [if_neg hr,sub_zero]
    let r := (((m*h)%Q:ℕ):ℝ)/(Q:ℝ)
    let z := (m:ℝ)*(y/(n:ℝ))
    have hRat := rationalResidue_gap_lower Q ((m*h)%Q) hQ (Nat.pos_of_ne_zero hr) (Nat.mod_lt _ hQ)
    have hRat' : 1/(Q:ℝ)≤circleGap r := hRat
    have hLip := circleGap_le_abs_sub_add r (r+z)
    have hz : |z|≤1/(2*(Q:ℝ)) := by unfold z; rw [←mul_div_assoc]; exact hW.trans hsmall
    have hgap : 1/(2*(Q:ℝ))≤circleGap (r+z) := by
      rw [show r-(r+z)= -z by ring,abs_neg] at hLip
      have hEq : 1/(Q:ℝ)=2*(1/(2*(Q:ℝ))) := by field_simp
      rw [hEq] at hRat'
      linarith
    have hBase := cosTailError_times_gap_le n (by omega) (r+z)
    have h : |cosTailError n (r+z)|≤2*(Q:ℝ)/(n:ℝ) := by
      apply (le_div_iff₀ hn').2
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgap hn'.le) (abs_nonneg (cosTailError n (r+z)))
      have hh' := hh.trans hBase
      have hE : (n:ℝ)*(1/(2*(Q:ℝ)))* |cosTailError n (r+z)|=(n:ℝ)* |cosTailError n (r+z)|/(2*(Q:ℝ)) := by ring
      rw [hE] at hh'
      have hfinal := (div_le_iff₀ (show 0<2*(Q:ℝ) by positivity)).1 hh'
      nlinarith
    have hpi : 0≤Real.pi^2/24 := by positivity
    exact h.trans (div_le_div_of_nonneg_right (by linarith) hn'.le)

theorem finiteMode_uniform_correction (S : Finset ℕ) (b : ℕ→ℝ) (Q h j k : ℕ) (hQ : 0<Q)
    (hm : ∀ m∈S,0<m) (hk : 2≤Q*k+j) (δ y : ℝ) (hδ : 0<δ)
    (hw : |y|≤((Q*k+j:ℕ):ℝ)*δ) (hy : y≠0)
    (hsmall : ∀ m∈S,(m:ℝ)*δ≤1/(2*(Q:ℝ))) :
    |finiteModeScalar S b Q h j k y-finiteModeProfile S b Q h y|≤
      finiteModeUniformConst S b Q/((Q*k+j:ℕ):ℝ) := by
  let K := 1+Real.pi^2/24+2*(Q:ℝ)
  have hn : 0<((Q*k+j:ℕ):ℝ) := by positivity
  unfold finiteModeScalar finiteModeProfile
  rw [←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ m∈S,|b m*cosTailError (Q*k+j) ((m:ℝ)*((h:ℝ)/(Q:ℝ)+y/((Q*k+j:ℕ):ℝ)))-b m*modeMicroscopicProfile Q h m y| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m∈S,|b m| *(K/((Q*k+j:ℕ):ℝ)) := by
      apply Finset.sum_le_sum
      intro m hm'
      rw [←mul_sub,abs_mul]
      exact mul_le_mul_of_nonneg_left (actual_mode_uniform_correction Q h m (Q*k+j) hQ (hm m hm') hk δ y hδ hw hy (hsmall m hm')) (abs_nonneg _)
    _ = K*finiteModeCoeffMass S b/((Q*k+j:ℕ):ℝ) := by rw [←Finset.sum_mul]; unfold finiteModeCoeffMass; ring
    _ ≤ _ := by unfold finiteModeUniformConst K; exact div_le_div_of_nonneg_right (by linarith) hn.le

#print axioms finiteModeProfile_power_envelope
#print axioms actual_mode_uniform_correction
#print axioms finiteMode_uniform_correction
end SineResonance
