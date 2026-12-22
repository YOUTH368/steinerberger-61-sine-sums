/- SPDX-License-Identifier: MIT -/
import GeneralLpIntegralBound
import GeneralLpPrefixRate
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace SineSquareTail
open Stein61Rate

theorem local_prefix_profile_measurable (M : ℕ) (r : ℝ) :
    Measurable (centeredPrefixProfile M r) := by
  have hmode (m : ℕ) : Measurable (localModeProfile m r) := by
    unfold localModeProfile
    split_ifs
    · exact cosTailErrorProfile_measurable.comp (by fun_prop)
    · exact measurable_const
  unfold centeredPrefixProfile
  exact (Finset.measurable_sum _ (fun m _ => (hmode m).const_mul _)).const_mul _

def prefixMicroscopicError (M n : ℕ) (c R : ℝ) : ℝ :=
  (2/Real.pi)*(kernelMicroscopicConst*((M:ℝ)*R)^2/(n:ℝ)+1/(c*(n:ℝ)))

/-- Explicit finite-n quantitative local weak-window error, for every p>1.
Unlike the qualitative DCT, all terms on the right are effective. -/
theorem centeredErrorPrefix_local_integral_rate (M n : ℕ) (hM : 0<M) (hn : 0<n)
    (p r δ c R : ℝ) (hp : 1<p) (hδ : 0<δ) (hc : 0<c) (hR : 1≤R)
    (hsep : localWindowSeparation M r δ c) (hcδ : δ≤c) (hcn : 1≤c*(n:ℝ))
    (hRwin : R≤(n:ℝ)*δ) (ψ : ℝ→ℝ) (hψ : Continuous ψ)
    (G L : ℝ) (hG : 0≤G) (hL : 0≤L) (hb : ∀ x, |ψ x|≤G)
    (hlip : ∀ x z, |ψ x-ψ z|≤L*|x-z|) :
    let B : ℝ := 2/Real.pi
    let A : ℝ := G*p*B^(p-1)*prefixMicroscopicError M n c R
    let D : ℝ := L*(R/(n:ℝ))*B^p
    |(n:ℝ)*(∫ x in r-δ..r+δ,ψ x*|centeredErrorPrefix n M x|^p) -
      ψ r*(∫ y, |centeredPrefixProfile M r y|^p)| ≤
      A*(2*R)+(A+D)*(4*(logSinRateConst+2*p)^p+2/(p-1))+
      (2*G*B^p)*(2*R^(1-p)/(p-1)) := by
  let B : ℝ := 2/Real.pi
  let ε := prefixMicroscopicError M n c R
  let A := G*p*B^(p-1)*ε
  let D := L*(R/(n:ℝ))*B^p
  let E := localRescaledWindow n M p r δ ψ
  let P : ℝ→ℝ := fun y => ψ r*|centeredPrefixProfile M r y|^p
  let U := localLpEnvelope p
  have hB : 0≤B := by dsimp [B]; positivity
  have hnR : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hp0 : 0<p := by linarith
  have hε : 0≤ε := by dsimp [ε,prefixMicroscopicError]; positivity [kernelMicroscopicConst_pos]
  have hA : 0≤A := by dsimp [A]; positivity
  have hD : 0≤D := by dsimp [D]; positivity
  have hEpoint (y : ℝ) (hy : y≠0) : |E y|≤G*B^p*U y := by
    unfold E localRescaledWindow
    by_cases hw : |y|≤(n:ℝ)*δ
    · rw [if_pos hw,abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      have h := centeredErrorPrefix_window_power_bound_uniform M n hn r δ c y p hδ hc hp hy hsep hw hcδ hcn
      exact (mul_le_mul (hb _) h (Real.rpow_nonneg (abs_nonneg _) _) hG).trans_eq (by dsimp [B,U];ring)
    · rw [if_neg hw,abs_zero]
      exact mul_nonneg (by positivity) (localLpEnvelope_nonneg p y hp0)
  have hPpoint (y : ℝ) (hy : y≠0) : |P y|≤G*B^p*U y := by
    unfold P
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact (mul_le_mul (hb _) (centeredPrefixProfile_power_bound_uniform M r p y hp hy)
      (Real.rpow_nonneg (abs_nonneg _) _) hG).trans_eq (by dsimp [B,U];ring)
  have hz : ∀ᵐ y : ℝ ∂volume, y≠0 := by rw [ae_iff];simp
  have hdom : Integrable (fun y : ℝ => (G*B^p)*U y) :=
    (localLpEnvelope_integrable p hp).const_mul _
  have hE : Integrable E := by
    apply hdom.mono' (localRescaledWindow_measurable n M p r δ ψ hψ.measurable).aestronglyMeasurable
    filter_upwards [hz] with y hy
    simpa only [Real.norm_eq_abs] using hEpoint y hy
  have hP : Integrable P := by
    have hpmeas := local_prefix_profile_measurable M r
    have hp0le : 0≤p := hp0.le
    have hPm : Measurable P := by unfold P; fun_prop
    apply hdom.mono' hPm.aestronglyMeasurable
    filter_upwards [hz] with y hy
    simpa only [Real.norm_eq_abs] using hPpoint y hy
  have hi : ∀ᵐ y : ℝ ∂volume, |y|≤R → |E y-P y|≤A*(1+U y)+D*U y := by
    filter_upwards [hz] with y hy
    intro hyR
    have hw := hyR.trans hRwin
    let a := centeredErrorPrefix n M (r+y/(n:ℝ))
    let b := centeredPrefixProfile M r y
    have ha : |a|^p≤B^p*U y :=
      centeredErrorPrefix_window_power_bound_uniform M n hn r δ c y p hδ hc hp hy hsep hw hcδ hcn
    have hb' : |b|^p≤B^p*U y := centeredPrefixProfile_power_bound_uniform M r p y hp hy
    have hab : |a-b|≤ε :=
      centeredErrorPrefix_local_error_bound M n hM hn r δ c y R hδ hc hy hR hyR hsep hw
    have hpw := power_difference_envelope_bound p B (U y) ε a b hp hB
      (localLpEnvelope_nonneg p y hp0) hε ha hb' hab
    have htest : |ψ (r+y/(n:ℝ))-ψ r|≤L*(R/(n:ℝ)) := by
      refine (hlip _ _).trans ?_
      rw [add_sub_cancel_left,abs_div,abs_of_pos hnR]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hyR hnR.le) hL
    unfold E localRescaledWindow P
    rw [if_pos hw]
    change |ψ (r+y/(n:ℝ))*|a|^p-ψ r*|b|^p|≤_
    rw [show ψ (r+y/(n:ℝ))*|a|^p-ψ r*|b|^p =
      ψ (r+y/(n:ℝ))*(|a|^p-|b|^p)+(ψ (r+y/(n:ℝ))-ψ r)*|b|^p by ring]
    calc
      _ ≤ |ψ (r+y/(n:ℝ))*(|a|^p-|b|^p)|+|(ψ (r+y/(n:ℝ))-ψ r)*|b|^p| := abs_add_le _ _
      _ ≤ G*(p*B^(p-1)*ε*(1+U y))+(L*(R/(n:ℝ)))*(B^p*U y) := by
        rw [abs_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact add_le_add (mul_le_mul (hb _) hpw (abs_nonneg _) hG)
          (mul_le_mul htest hb' (Real.rpow_nonneg (abs_nonneg _) _) (by positivity))
      _ = _ := by dsimp [A,D];ring
  have ht : ∀ᵐ y : ℝ ∂volume,R< |y|→|E y-P y|≤(2*G*B^p)*U y := by
    filter_upwards [hz] with y hy
    intro _
    have h := abs_add_le (E y) (-P y)
    rw [abs_neg] at h
    calc
      _ ≤ |E y|+|P y| := by simpa only [sub_eq_add_neg] using h
      _ ≤ G*B^p*U y+G*B^p*U y := add_le_add (hEpoint y hy) (hPpoint y hy)
      _ = _ := by ring
  have h := integral_error_from_envelope p R A D (2*G*B^p) hp hR hA hD (by positivity) E P hE hP hi ht
  change |(∫ y,localRescaledWindow n M p r δ ψ y)-(∫ y,ψ r*|centeredPrefixProfile M r y|^p)|≤_ at h
  rw [localRescaledWindow_integral_eq_scaled M n hn p r δ hδ.le ψ,integral_const_mul] at h
  exact h

#print axioms centeredErrorPrefix_local_integral_rate
end SineSquareTail
