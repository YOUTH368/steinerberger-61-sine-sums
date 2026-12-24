/- SPDX-License-Identifier: MIT -/
import ActualFiniteModeLocalTransfer
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter Finset
open scoped Topology BigOperators Interval
namespace SineResonance
open SineSquareTail Stein61Rate Stein61 Stein61Fourier SingleModeSuperquadratic

def finiteModeSafeRadius (S : Finset ℕ) (Q : ℕ) : ℝ :=
    1/(2*(Q:ℝ)*(1+∑ m∈S,(m:ℝ)))

theorem finiteModeSafeRadius_conditions (S : Finset ℕ) (Q : ℕ) (hQ : 0<Q) :
    0<finiteModeSafeRadius S Q ∧ finiteModeSafeRadius S Q≤1/2 ∧
      (∀ m∈S,(m:ℝ)*finiteModeSafeRadius S Q≤1/(2*(Q:ℝ))) := by
  have hQ' : 0<(Q:ℝ) := by exact_mod_cast hQ
  have hQ1 : 1≤(Q:ℝ) := by exact_mod_cast hQ
  have hS : 0≤∑ m∈S,(m:ℝ) := Finset.sum_nonneg fun _ _=>Nat.cast_nonneg _
  unfold finiteModeSafeRadius
  refine ⟨by positivity,?_,?_⟩
  · apply one_div_le_one_div_of_le (by norm_num)
    have hh := mul_le_mul_of_nonneg_left hQ1 (show 0≤2*(1+∑ m∈S,(m:ℝ)) by positivity)
    nlinarith
  · intro m hm
    have hM : (m:ℝ)≤∑ j∈S,(j:ℝ) := Finset.single_le_sum (f:=fun j : ℕ=>(j:ℝ)) (fun _ _=>Nat.cast_nonneg _) hm
    rw [mul_one_div]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by nlinarith)

theorem finiteModeProfile_power_envelope_both (S : Finset ℕ) (b : ℕ→ℝ) (Q h : ℕ)
    (p : ℝ) (hp : 2<p) (hm : ∀ m∈S,0<m) :
    (∀ y≠0, |finiteModeProfile S b Q h y|^(p-1)≤finiteModeEnvelopeConst S b p*localLpEnvelope (p-1) y) ∧
    (∀ y≠0, |finiteModeProfile S b Q h y|^p≤finiteModeEnvelopeConst S b p*localLpEnvelope p y) := by
  constructor
  · intro y hy
    have hb := finiteModeProfile_power_envelope S b Q h (p-1) y (by linarith) hy hm
    apply hb.trans
    unfold finiteModeEnvelopeConst
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Real.rpow_nonneg (finiteModeCoeffMass_nonneg S b) _)) (localLpEnvelope_nonneg (p-1) y (by linarith))
  · intro y hy
    have hb := finiteModeProfile_power_envelope S b Q h p y (by linarith) hy hm
    apply hb.trans
    unfold finiteModeEnvelopeConst
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.rpow_nonneg (finiteModeCoeffMass_nonneg S b) _)) (localLpEnvelope_nonneg p y (by linarith))

/-- Actual arbitrary finite signed Fourier local mass first correction at a
rational center, along any fixed rational residue progression. No analytic
hypothesis remains; δ is any sufficiently small fixed physical radius. -/
theorem actual_finite_localMass_first_correction (S : Finset ℕ) (b : ℕ→ℝ) (Q h j : ℕ)
    (hQ : 0<Q) (hm : ∀ m∈S,0<m) (p δ : ℝ) (hp : 2<p) (hδ : 0<δ) (hδ2 : δ≤1/2)
    (hsmall : ∀ m∈S,(m:ℝ)*δ≤1/(2*(Q:ℝ))) :
    Tendsto (fun k=>((Q*k+j:ℕ):ℝ)*
      ((∫ y,generalCutActual (fun k=>Q*k+j) (finiteModeScalar S b Q h j) p δ k y)-
        (∫ y,|finiteModeProfile S b Q h y|^p))) atTop
      (𝓝 (∫ y,(p* |finiteModeProfile S b Q h y|^(p-2)*finiteModeProfile S b Q h y)*
        finiteModeCorrection S b Q h j y)) := by
  obtain ⟨hP,hP'⟩ := finiteModeProfile_power_envelope_both S b Q h p hp hm
  exact general_localMass_first_correction (fun k=>Q*k+j) (progression_tendsto Q j hQ)
    (finiteModeProfile S b Q h) (finiteModeCorrection S b Q h j) (finiteModeScalar S b Q h j)
    p δ (finiteModeEnvelopeConst S b p) (finiteModeUniformConst S b Q) hp hδ hδ2
    (finiteModeEnvelopeConst_nonneg S b p) (finiteModeUniformConst_pos S b Q)
    (finiteModeProfile_measurable S b Q h) (finiteModeScalar_measurable S b Q h j)
    hP hP' (fun k hk y hy hw=>finiteMode_uniform_correction S b Q h j k hQ hm hk δ y hδ hw hy hsmall)
    (fun y hy=>actual_finite_mode_first_correction S b Q h j hQ hm y hy)

/-- Actual first absolute moment of the finite local Fourier density; the
optional fixed macroscopic exterior cutoff gives zero in the limit. -/
theorem actual_finite_localMoment_tendsto (S : Finset ℕ) (b : ℕ→ℝ) (Q h j : ℕ)
    (hQ : 0<Q) (hm : ∀ m∈S,0<m) (p δ : ℝ) (hp : 2<p) (hδ : 0<δ) (hδ2 : δ≤1/2)
    (hsmall : ∀ m∈S,(m:ℝ)*δ≤1/(2*(Q:ℝ)))
    (ε : Option ℝ) (hε : ∀ e,ε=some e→0<e) :
    Tendsto (fun k=>∫ y,generalMomentFiltered (fun k=>Q*k+j) (finiteModeScalar S b Q h j) p δ ε k y) atTop
      (𝓝 (match ε with | none=>∫ y,|y| * |finiteModeProfile S b Q h y|^p | some _=>0)) := by
  have hP := (finiteModeProfile_power_envelope_both S b Q h p hp hm).2
  exact general_localMoment_tendsto (fun k=>Q*k+j) (progression_tendsto Q j hQ)
    (finiteModeProfile S b Q h) (finiteModeCorrection S b Q h j) (finiteModeScalar S b Q h j)
    p δ (finiteModeEnvelopeConst S b p) (finiteModeUniformConst S b Q) hp hδ hδ2
    (finiteModeEnvelopeConst_nonneg S b p) (finiteModeUniformConst_pos S b Q)
    (finiteModeScalar_measurable S b Q h j)
    hP (fun k hk y hy hw=>finiteMode_uniform_correction S b Q h j k hQ hm hk δ y hδ hw hy hsmall)
    (fun y hy=>actual_finite_mode_first_correction S b Q h j hQ hm y hy) ε hε

theorem actual_finite_localMass_safeRadius_first_correction (S : Finset ℕ) (b : ℕ→ℝ) (Q h j : ℕ)
    (hQ : 0<Q) (hm : ∀ m∈S,0<m) (p : ℝ) (hp : 2<p) :
    Tendsto (fun k=>((Q*k+j:ℕ):ℝ)*
      ((∫ y,generalCutActual (fun k=>Q*k+j) (finiteModeScalar S b Q h j) p (finiteModeSafeRadius S Q) k y)-
        (∫ y,|finiteModeProfile S b Q h y|^p))) atTop
      (𝓝 (∫ y,(p* |finiteModeProfile S b Q h y|^(p-2)*finiteModeProfile S b Q h y)*
        finiteModeCorrection S b Q h j y)) := by
  obtain ⟨hd,hd2,hs⟩ := finiteModeSafeRadius_conditions S Q hQ
  exact actual_finite_localMass_first_correction S b Q h j hQ hm p _ hp hd hd2 hs

theorem actual_finite_localMoment_safeRadius_tendsto (S : Finset ℕ) (b : ℕ→ℝ) (Q h j : ℕ)
    (hQ : 0<Q) (hm : ∀ m∈S,0<m) (p : ℝ) (hp : 2<p)
    (ε : Option ℝ) (hε : ∀ e,ε=some e→0<e) :
    Tendsto (fun k=>∫ y,generalMomentFiltered (fun k=>Q*k+j) (finiteModeScalar S b Q h j) p (finiteModeSafeRadius S Q) ε k y) atTop
      (𝓝 (match ε with | none=>∫ y,|y| * |finiteModeProfile S b Q h y|^p | some _=>0)) := by
  obtain ⟨hd,hd2,hs⟩ := finiteModeSafeRadius_conditions S Q hQ
  exact actual_finite_localMoment_tendsto S b Q h j hQ hm p _ hp hd hd2 hs ε hε

#print axioms actual_finite_localMass_safeRadius_first_correction
#print axioms actual_finite_localMoment_safeRadius_tendsto
end SineResonance
