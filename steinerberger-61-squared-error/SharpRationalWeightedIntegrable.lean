/- SPDX-License-Identifier: MIT -/
import SharpRationalConditionalBounds
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

/-- Both the actual localized profile and its limiting resonant profile
have integrable p-powers after weighting by a bounded measurable test. -/
theorem sharpRationalProfiles_weighted_integrable (n : ℕ) (hn : 2≤n)
    (hmidpoint : ∀ t : ℝ,t≠0 → |t|≤(n:ℝ)/2 →
      |cosTailError n (t/(n:ℝ))-cosTailErrorProfile t|≤ sharpGroupMidpointConst/(n:ℝ))
    (M : Finset ℕ) (w : ℕ→ℝ) (q : ℕ) (hq : 0<q) (hM : ∀ a∈M,0<a)
    (hw : ∀ a∈M,0≤w a) (p : ℝ) (hp : 1<p) (ψ : ℝ→ℝ) (hψ : Measurable ψ)
    (G : ℝ) (hG : 0≤G) (hb : ∀ x,|ψ x|≤G) (r : ℝ) :
    Integrable (fun y=>ψ (r+y/(n:ℝ))*|sharpRationalLift n M w q y|^p) ∧
    Integrable (fun y=>ψ r*|sharpRationalLimit M w q y|^p) := by
  let A := sharpRationalMass M w q
  let H (y : ℝ) := G*A^p*localLpEnvelope p ((q:ℝ)*y)
  have hA : 0≤A := sharpRationalMass_nonneg M w q hw
  have hqR : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  have hHI : Integrable H := by
    unfold H
    exact ((integrable_comp_mul_left_iff _ hqR.ne').2 (localLpEnvelope_integrable p hp)).const_mul _
  have hzero : ∀ᵐ y : ℝ ∂volume,y≠0 := by rw [ae_iff];simp
  have hpow (y : ℝ) (hy : y≠0) :
      |sharpRationalLift n M w q y|^p≤A^p*localLpEnvelope p ((q:ℝ)*y) ∧
      |sharpRationalLimit M w q y|^p≤A^p*localLpEnvelope p ((q:ℝ)*y) := by
    have h := sharpRationalActual_profile_bounds n hn hmidpoint M w q hq hM hw p y hp hy
    have he : sharpGroupEnvelope p ((q:ℝ)*|y|)=sharpGroupEnvelope p ((q:ℝ)*y) := by
      rw [show (q:ℝ)*|y|= |(q:ℝ)*y| by rw [abs_mul,abs_of_pos hqR],sharpGroupEnvelope_abs]
    have hJ := sharpGroupEnvelope_nonneg p ((q:ℝ)*y) hp
    have hh1 := h.2.1
    have hh2 := h.2.2
    rw [he] at hh1 hh2
    have hp0 : 0≤p := by linarith
    have h1 := Real.rpow_le_rpow (abs_nonneg _) hh1 hp0
    have h2 := Real.rpow_le_rpow (abs_nonneg _) hh2 hp0
    rw [Real.mul_rpow hA hJ,sharpGroupEnvelope_power _ _ hp] at h1 h2
    exact ⟨h1,h2⟩
  constructor
  · apply hHI.mono'
    · have h := sharpRationalLift_measurable n M w q
      exact (show Measurable _ by fun_prop).aestronglyMeasurable
    · filter_upwards [hzero] with y hy
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      calc
        _ ≤ G*|sharpRationalLift n M w q y|^p := mul_le_mul_of_nonneg_right (hb _) (by positivity)
        _ ≤ G*(A^p*localLpEnvelope p ((q:ℝ)*y)) := mul_le_mul_of_nonneg_left (hpow y hy).1 hG
        _ = H y := by unfold H;ring
  · apply hHI.mono'
    · have h := sharpRationalLimit_measurable M w q
      exact (show Measurable _ by fun_prop).aestronglyMeasurable
    · filter_upwards [hzero] with y hy
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      calc
        _ ≤ G*|sharpRationalLimit M w q y|^p := mul_le_mul_of_nonneg_right (hb _) (by positivity)
        _ ≤ G*(A^p*localLpEnvelope p ((q:ℝ)*y)) := mul_le_mul_of_nonneg_left (hpow y hy).2 hG
        _ = H y := by unfold H;ring

#print axioms sharpRationalProfiles_weighted_integrable
end SineSquareTail
