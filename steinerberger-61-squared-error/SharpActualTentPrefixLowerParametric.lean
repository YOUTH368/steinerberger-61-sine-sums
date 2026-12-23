/- SPDX-License-Identifier: MIT -/
import SharpActualTentPrefixLower
set_option warningAsError true
noncomputable section
open Set Finset MeasureTheory
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier SineSharpLower

/-- Parametric signed tent lower estimate for every p>1. The only mixed
contribution premise is an externally supplied bound, so the same positive
zero-group construction applies above and below the critical p=2. -/
theorem sharpActualTentPrefixLower_parametric (n M : ℕ) (hn : 2≤n) (hM : 0<M)
    (p : ℝ) (hp : 1<p) (α : ℝ) (hα : 0<α) (hα1 : α≤1)
    (hnlarge : 40/α≤(n:ℝ))
    (hmidpoint : ∀ t : ℝ,t≠0 → |t|≤(n:ℝ)/2 →
      |cosTailError n (t/(n:ℝ))-cosTailErrorProfile t|≤ sharpGroupMidpointConst/(n:ℝ))
    (K : ℝ→ℝ)
    (hK : ∀ t≠0, min ((sharpGroupEnvelope p t)^(p-1)/(n:ℝ)) ((sharpGroupEnvelope p t)^p)≤K t ∧
      min 1 (|t|/(n:ℝ))*(sharpGroupEnvelope p t)^p≤K t)
    (hKI : Integrable K) (hK0 : 0≤∫ t,K t)
    (R Bmix : ℝ) (hR : 0≤R) (hBmix : 0≤Bmix)
    (hKB : (∫ t,K t)≤ sharpProfileConst p*R)
    (hMix : -((α/2)*Bmix*R)≤
      (n:ℝ)*(∫ x in (0:ℝ)..1,tentRing α x*|centeredErrorPrefix n M x|^p)-
      ∑ r∈adaptiveCenters M,sharpPrefixActualGroupTest n M p (tentRing α) r) :
    tentRingLowerConstant p*α^(2-p)*(n:ℝ)^(1-p)-
      (Bmix+(p*sharpGroupMidpointConst+3)*sharpProfileConst p*sharpTentTailConst p)*α*R≤
      (n:ℝ)*(∫ x in (0:ℝ)..1,tentRing α x*|centeredErrorPrefix n M x|^p)-
        ∑' r : RationalCyclePoint,prefixRationalAtomWeight M p (tentRing α) r := by
  classical
  let ψ := tentRing α
  let P := sharpPositivePrefix M
  let w := sharpFourierWeight
  let S := adaptiveCenters M
  let r0 := sharpIntegerRoot
  let E := (n:ℝ)^(1-p)
  let A := tentRingLowerConstant p*α^(2-p)*E
  let C := (α/2)*p*sharpGroupMidpointConst+α+1
  let U (r : RationalCyclePoint) := sharpPrefixActualGroupTest n M p ψ r
  let V (r : RationalCyclePoint) := prefixRationalAtomWeight M p ψ r
  let F := (n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|centeredErrorPrefix n M x|^p)
  let T := S.filter (fun r=>0< ψ (rationalCycleReal r))
  have hP : ∀ a∈P,0<a := fun a ha=>(sharpPositivePrefix_mem M a).mp ha |>.1
  have hw : ∀ a∈P,0≤w a := fun a _=>sharpPrefix_weight_nonneg a
  have hψ : Measurable ψ := by
    apply Continuous.measurable
    apply (LipschitzWith.continuous (K:=1) ?_)
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using tentRing_lip_one α x y
  have hper : Function.Periodic ψ 1 := tentRing_periodic α
  have hb (x : ℝ) : |ψ x|≤α/2 := by
    rw [abs_of_nonneg (tentRing_nonneg _ _)]
    exact tentRing_le α x hα.le
  have hLip (x y : ℝ) : |ψ x-ψ y|≤1*|x-y| := by rw [one_mul];exact tentRing_lip_one α x y
  have hr0 : r0∈S := sharpIntegerRoot_mem M hM
  have hψ0 : ψ (rationalCycleReal r0)=0 := tentRing_integer_root α
  have hU0 : A≤U r0 := by
    unfold A U sharpPrefixActualGroupTest
    have he : Int.fract (rationalCycleReal r0)=0 := by simp [r0,sharpIntegerRoot,rationalCycleReal]
    rw [he]
    exact sharpActualTentZeroGroup_lower n M hn hM p hp α hα hα1 hnlarge
  have hUpos (r : RationalCyclePoint) : 0≤U r := by
    unfold U sharpPrefixActualGroupTest
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun x=>mul_nonneg (tentRing_nonneg _ _) (by positivity))
  have hV0 (r : RationalCyclePoint) (h : ψ (rationalCycleReal r)=0) : V r=0 := by
    unfold V prefixRationalAtomWeight
    rw [h,zero_mul]
  have hC : 0≤C := by unfold C;have hc := sharpGroupMidpointConst_ge_two;positivity
  have hC' : C≤p*sharpGroupMidpointConst+3 := by
    unfold C
    nlinarith [mul_nonneg (by linarith : 0≤1-α/2)
      (mul_nonneg (by linarith : 0≤p) (by linarith [sharpGroupMidpointConst_ge_two] : 0≤ sharpGroupMidpointConst))]
  let B (r : RationalCyclePoint) := C*(sharpRationalMass P w r.1.den)^p/(r.1.den:ℝ)*(∫ t,K t)
  have hneg (r : RationalCyclePoint) : -B r≤U r-V r := by
    have ht := sharpRationalWeightedProfile_test_discrepancy n hn hmidpoint P w r.1.den
      (Rat.den_pos _) hP hw p hp K hK hKI ψ hψ (α/2) 1 (by positivity) zero_le_one hb hLip (rationalCycleReal r)
    simp_rw [show ∀y,sharpRationalLimit P w r.1.den y=-centeredPrefixProfile M (rationalCycleReal r) y from sharpPrefix_rational_limit M r,abs_neg] at ht
    unfold U sharpPrefixActualGroupTest V prefixRationalAtomWeight
    rw [sharpRationalGroup_integral_transport n (by omega) P w r hP p (by linarith) ψ hper]
    simpa only [B,C,show 2*(α/2)=α by ring] using (abs_le.mp ht).1
  have hpoint (r : RationalCyclePoint) (_hr : r∈S) :
      (if r=r0 then A else 0)-(if 0< ψ (rationalCycleReal r) then B r else 0)≤U r-V r := by
    by_cases h : r=r0
    · subst r
      rw [if_pos rfl,hψ0,if_neg (lt_irrefl 0),sub_zero,hV0 r0 hψ0,sub_zero]
      exact hU0
    · rw [if_neg h]
      by_cases hpos : 0< ψ (rationalCycleReal r)
      · rw [if_pos hpos,zero_sub]
        exact hneg r
      · have he : ψ (rationalCycleReal r)=0 := le_antisymm (le_of_not_gt hpos) (tentRing_nonneg _ _)
        rw [if_neg hpos,sub_zero,hV0 r he,sub_zero]
        exact hUpos r
  have hsum : A-(∑ r∈T,B r)≤(∑ r∈S,U r)-(∑ r∈S,V r) := by
    rw [←Finset.sum_sub_distrib]
    have h := Finset.sum_le_sum hpoint
    rw [Finset.sum_sub_distrib,Finset.sum_ite_eq',if_pos hr0,←Finset.sum_filter] at h
    exact h
  have hmass := tentRing_supported_mass_power_sum M T p hp α hα
    (fun r hr=>(Finset.mem_filter.mp hr).2)
  have hBsum : (∑ r∈T,B r)≤C*(∫ t,K t)*α*sharpTentTailConst p := by
    calc
      _ = (C*(∫ t,K t))*∑ r∈T,(sharpRationalMass P w r.1.den)^p/(r.1.den:ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r hr
        unfold B
        ring
      _ ≤ (C*(∫ t,K t))*(α*sharpTentTailConst p) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC hK0)
        exact hmass
      _ = _ := by ring
  have hmixlo : -((α/2)*Bmix*R)≤F-∑ r∈S,U r := hMix
  have hT := sharpTentTailConst_nonneg p
  have hJ : 0≤ sharpProfileConst p := by
    unfold sharpProfileConst
    have hD : 0≤logSinRateConst+2*p := by linarith [logSinRateConst_nonneg]
    have hp1 : 0<p-1 := by linarith
    positivity
  have hbneg :
      C*(∫ t,K t)*α*sharpTentTailConst p≤
      (p*sharpGroupMidpointConst+3)*sharpProfileConst p*sharpTentTailConst p*α*R := by
    calc
      _ ≤ (p*sharpGroupMidpointConst+3)*(sharpProfileConst p*R)*α*sharpTentTailConst p :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul hC' hKB hK0 (by have hc:=sharpGroupMidpointConst_ge_two;positivity)) hα.le) hT
      _ = _ := by ring
  rw [prefixRationalAtomWeight_tsum_eq_adaptiveCenters M p (by linarith) ψ]
  change _≤F-∑ r∈S,V r
  have hwhole : A-(∑ r∈T,B r)-(α/2)*Bmix*R≤F-∑ r∈S,V r := by linarith only [hsum,hmixlo]
  have he : 0≤α*Bmix*R := by positivity
  calc
    _ ≤ A-(∑ r∈T,B r)-(α/2)*Bmix*R := by
      have heq : tentRingLowerConstant p*α^(2-p)*(n:ℝ)^(1-p)-
          (Bmix+(p*sharpGroupMidpointConst+3)*sharpProfileConst p*sharpTentTailConst p)*α*R=
          A-(α*Bmix*R+(p*sharpGroupMidpointConst+3)*sharpProfileConst p*sharpTentTailConst p*α*R) := by
        unfold A E
        ring
      rw [heq]
      nlinarith only [hBsum,hbneg,he]
    _ ≤ _ := hwhole

#print axioms sharpActualTentPrefixLower_parametric
end SineSquareTail
