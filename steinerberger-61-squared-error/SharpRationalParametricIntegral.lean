/- SPDX-License-Identifier: MIT -/
import SharpRationalPointwiseParametric
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

/-- Actual weighted rational profile error integrated on the complete
scaled line, with denominator factor and sharp noncritical rate. -/
theorem sharpRationalWeightedProfile_integral (n : ℕ) (hn : 2≤n)
    (hmidpoint : ∀ t : ℝ,t≠0 → |t|≤(n:ℝ)/2 → |cosTailError n (t/(n:ℝ))-cosTailErrorProfile t|≤sharpGroupMidpointConst/(n:ℝ))
    (M : Finset ℕ)
    (w : ℕ→ℝ) (q : ℕ) (hq : 0<q) (hM : ∀ a∈M,0<a) (hw : ∀ a∈M,0≤w a)
    (p : ℝ) (hp : 1<p) (K : ℝ→ℝ)
    (hK : ∀ t≠0, min ((sharpGroupEnvelope p t)^(p-1)/(n:ℝ)) ((sharpGroupEnvelope p t)^p)≤K t ∧
      min 1 (|t|/(n:ℝ))*(sharpGroupEnvelope p t)^p≤K t)
    (hKI : Integrable K)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ)
    (G L : ℝ) (hG : 0≤G) (hL : 0≤L)
    (hb : ∀ x,|ψ x|≤G) (hLip : ∀ x z,|ψ x-ψ z|≤L*|x-z|) (r : ℝ) :
    (∫ y,abs (ψ (r+y/(n:ℝ))*|sharpRationalLift n M w q y|^p-
        ψ r*|sharpRationalLimit M w q y|^p))≤
      (G*p*sharpGroupMidpointConst+2*G+L)*(sharpRationalMass M w q)^p/(q:ℝ)*
        (∫ t,K t) := by
  let A := sharpRationalMass M w q
  let B := (G*p*sharpGroupMidpointConst+2*G+L)*A^p
  let F (y : ℝ) := abs (ψ (r+y/(n:ℝ))*|sharpRationalLift n M w q y|^p-
        ψ r*|sharpRationalLimit M w q y|^p)
  let H (y : ℝ) := B*K ((q:ℝ)*y)
  have hqR : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  have hnR : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hB : 0≤B := by
    have hA := sharpRationalMass_nonneg M w q hw
    have hC := sharpGroupMidpointConst_ge_two
    unfold B A
    positivity
  have hHI : Integrable H := by
    unfold H
    exact ((integrable_comp_mul_left_iff _ hqR.ne').2
      hKI).const_mul _
  have hF : Measurable F := by
    unfold F
    have h₁ := sharpRationalLift_measurable n M w q
    have h₂ := sharpRationalLimit_measurable M w q
    fun_prop
  have hzero : ∀ᵐ y : ℝ ∂volume,y≠0 := by rw [ae_iff];simp
  have hbound : F≤ᵐ[volume]H := by
    filter_upwards [hzero] with y hy
    exact sharpRationalWeightedProfile_pointwise n hn hmidpoint M w q hq hM hw p hp K hK ψ G L hG hL hb hLip r y hy
  have hFI : Integrable F := by
    apply hHI.mono' hF.aestronglyMeasurable
    filter_upwards [hbound] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (abs_nonneg _)]
    exact hy
  have h := integral_mono_ae hFI hHI hbound
  unfold H at h
  rw [integral_const_mul,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hqR),smul_eq_mul] at h
  refine h.trans_eq ?_
  unfold B A
  ring

#print axioms sharpRationalWeightedProfile_integral
end SineSquareTail
