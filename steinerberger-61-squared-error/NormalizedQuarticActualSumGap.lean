/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticActualSumAuxMinimal
import NormalizedQuarticActualSumPhase
import NormalizedQuarticSumWeakRationalCaps
import NormalizedQuarticSumUltraScalarOnly
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace SineResonance
open SineSquareTail SineMovingRing Stein61 Stein61Rate SingleModeSuperquadratic NormalizedQuarticGap QuarticProfiniteTransfer

theorem canonicalQuarticSum_proxy_bridge (N j : ℕ) (hM : 0 < canonicalGridMtotal N) :
    quarticNormalizedResidueLP true N j = LPOptimal true (rationalGrid (modulus N))
      (proxyCoeff (rationalGrid (modulus N)) (canonicalGridAtomProb N)
        (finiteGridPhaseCorrection (sharpPositivePrefix N) sharpFourierWeight (modulus N) j)
        (canonicalGridMtotal N)) (canonicalQuarticRawFirstMoment N/canonicalGridMtotal N) := by
  have hS : ∀ m∈sharpPositivePrefix N,0 < m :=
    fun m hm=>(sharpPositivePrefix_mem N m).1 hm |>.1
  unfold quarticNormalizedResidueLP
  simp_rw [show 2*Nat.factorial N=modulus N from rfl]
  have hbridge : gridNormalizedMassCorrection (sharpPositivePrefix N) sharpFourierWeight (modulus N) j 4 =
      proxyCoeff (rationalGrid (modulus N)) (finiteGridAtomProbability (sharpPositivePrefix N) sharpFourierWeight (modulus N))
        (finiteGridPhaseCorrection (sharpPositivePrefix N) sharpFourierWeight (modulus N) j)
        (gridTotalAtomMass (sharpPositivePrefix N) sharpFourierWeight (modulus N) 4) := by
    funext r
    exact finiteGridNormalized_phase_bridge _ _ _ j hS hM r
  rw [hbridge,canonicalQuarticNormalizedMoment_eq N]
  rfl

/-- Parameterized actual finite sum comparison: only aggregate analytic scalar
bounds remain as hypotheses. All finite grid, phase and normalization data
are computed by the canonical prefix. -/
theorem canonicalQuarticGrid_sum_gap_from_abstractBounds (N : ℕ) (hN:3 ≤ N)
    (hM₁ : (3:ℝ)/8 < truncatedM N 1)
    (β K m : ℝ) (hβ:0 < β) (hK:0 < K) (hm:0 < m)
    (hboost : canonicalQuarticRawFirstMoment N+7*β ≤ 2*(truncatedB N 2+2*truncatedB N 3)-2*Bbar*sumNuOutBar)
    (hmargin : m ≤ min (truncatedB N 2) (2*truncatedB N 3)-4*Tbar-
      (2*Bbar+4*Tbar)*sumNuOutBar)
    (hKcap : Bbar+4*Tbar ≤ K) :
    min (β/2) (m*(β/(2*K)))/Mbar ≤ quarticNormalizedResidueLP true N 0-quarticNormalizedResidueLP true N 2 := by
  let Q := modulus N
  let S := sharpPositivePrefix N
  let B := finiteGridPhaseCorrection S sharpFourierWeight Q 0
  let D := finiteGridPhaseCorrection S sharpFourierWeight Q 2
  let t := canonicalQuarticTailGrid N
  have hspecial := canonicalQuarticGrid_special N hN
  have htd := canonicalQuarticTailGrid_subset_disjoint N hN
  have hphase := canonicalQuarticSum_phase_props N hN
  change (∀r∈rationalGrid Q,0 ≤ B r) ∧
    (B (1/2)=truncatedB N 2 ∧ B (1/3)=truncatedB N 3 ∧ B (2/3)=truncatedB N 3) ∧
    (D (1/2)=truncatedB N 2 ∧ D (1/3)= -truncatedB N 3 ∧ D (2/3)= -truncatedB N 3) ∧
    (∀r∈rationalGrid Q, |D r| ≤ B r+4*(if r∈t then B r else 0)) ∧
    (∑ r∈rationalGrid Q,B r) ≤ Bbar ∧ (∑ r∈t,B r) ≤ Tbar at hphase
  obtain ⟨hBnonneg,hBs,hDs,hDabs,hBcap,hTcap⟩ := hphase
  have hMlow : (3:ℝ)/8 < canonicalGridMtotal N := canonicalQuarticGrid_mass_lower N hM₁
  have hMpos : 0 < canonicalGridMtotal N := by linarith
  have hν := canonicalGridAtomProb_nonneg N hMpos
  have hνsum := canonicalGridAtomProb_sum N hMpos
  let A := ∑ r∈rationalGrid Q,B r
  let T := ∑ r∈t,B r
  let e := 1-canonicalGridAtomProb N 0
  have hA : 0 ≤ A := sum_nonneg hBnonneg
  have hT : 0 ≤ T := sum_nonneg (fun r hr=>hBnonneg r (htd.1 hr))
  have he : 0 ≤ e := by
    have hh := Finset.single_le_sum (fun r _=>hν r) hspecial.2.1
    rw [hνsum] at hh
    unfold e
    linarith
  have hecap : e ≤ sumNuOutBar := canonicalGridNuOut_cap N hMlow
  have hbe : A*e ≤ Bbar*sumNuOutBar := mul_le_mul hBcap hecap he (hA.trans hBcap)
  have hboost' : canonicalQuarticRawFirstMoment N+7*β ≤ 2*(truncatedB N 2+2*truncatedB N 3)-2*A*e := by linarith
  have hte : (2*A+4*T)*e ≤ (2*Bbar+4*Tbar)*sumNuOutBar := by
    apply mul_le_mul _ hecap he _
    · linarith
    · linarith
  have hmargin' : m ≤ min (truncatedB N 2) (2*truncatedB N 3)-4*T-(2*A+4*T)*e := by
    linarith
  have hKcap' : A+4*T ≤ K := by linarith
  have hcomp := normalized_sumLP_proxy_gap (rationalGrid Q) t (canonicalGridAtomProb N)
    B D (truncatedB N 2) (truncatedB N 3) (canonicalGridMtotal N) (canonicalQuarticRawFirstMoment N)
    β K m hspecial.1 hspecial.2.1 htd.1 htd.2 (fun r _=>hν r) hνsum hBnonneg
    (truncatedB_nonneg N 2 (by decide)) (truncatedB_nonneg N 3 (by decide)) hMpos
    (canonicalQuarticRawFirstMoment_nonneg N)
    hBs hDs hDabs hβ hK hm hboost' hKcap' hmargin'
  have hmass : canonicalGridMtotal N ≤ Mbar := canonicalGridMtotal_upper N
  have hnum : 0 ≤ min (β/2) (m*(β/(2*K))) := by positivity
  have hcomp' := (div_le_div_of_nonneg_left hnum hMpos hmass).trans hcomp
  rw [canonicalQuarticSum_proxy_bridge N 0 hMpos,canonicalQuarticSum_proxy_bridge N 2 hMpos]
  exact hcomp'

theorem canonicalQuarticGrid_sum_gap_from_scalarBounds (N : ℕ) (hN:3 ≤ N)
    (hM₁ : (3:ℝ)/8 < truncatedM N 1)
    (hb : sumB2Lower ≤ truncatedB N 2) (hc : sumB3Lower ≤ truncatedB N 3)
    (hIcap : canonicalQuarticRawFirstMoment N ≤ sumRawIUpper) :
    sumGap ≤ quarticNormalizedResidueLP true N 0-quarticNormalizedResidueLP true N 2 := by
  obtain ⟨hboost,hmargin,hβ,hm,hK,_⟩ := sumScalar_rational_caps
  apply canonicalQuarticGrid_sum_gap_from_abstractBounds N hN hM₁ sumBeta sumKbar sumMargin hβ hK hm
  · linarith
  · have hmin := min_le_min hb (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2))
    linarith
  · exact le_rfl

theorem actualQuartic_normalized_sum_eventual_grid_gap
    (hscalar : ∀ᶠ N in atTop, sumB2Lower ≤ truncatedB N 2 ∧ sumB3Lower ≤ truncatedB N 3 ∧
      canonicalQuarticRawFirstMoment N ≤ sumRawIUpper) :
    ∀ᶠ N in atTop, sumGap ≤ quarticNormalizedResidueLP true N 0-quarticNormalizedResidueLP true N 2 := by
  filter_upwards [eventually_ge_atTop (3:ℕ),truncatedM_one_eventually_lower,hscalar] with N hN hM₁ h
  exact canonicalQuarticGrid_sum_gap_from_scalarBounds N hN hM₁ h.1 h.2.1 h.2.2

theorem canonicalQuarticGrid_sum_gap_from_weakScalarBounds (N : ℕ) (hN:3 ≤ N)
    (hM₁ : (3:ℝ)/8 < truncatedM N 1)
    (hb : sumWeakB2Lower ≤ truncatedB N 2) (hc : sumWeakB3Lower ≤ truncatedB N 3)
    (hIcap : canonicalQuarticRawFirstMoment N ≤ sumWeakRawIUpper) :
    sumWeakGap ≤ quarticNormalizedResidueLP true N 0-quarticNormalizedResidueLP true N 2 := by
  obtain ⟨hboost,hmargin,hβ,hm,hK,_⟩ := sumWeakScalar_rational_caps
  rw [show sumWeakNuOutBar=sumNuOutBar from rfl] at hboost hmargin
  apply canonicalQuarticGrid_sum_gap_from_abstractBounds N hN hM₁ sumWeakBeta sumWeakKbar sumWeakMargin hβ hK hm
  · linarith
  · have hmin := min_le_min hb (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2))
    linarith
  · exact le_rfl

theorem actualQuartic_normalized_sum_weak_eventual_grid_gap
    (hscalar : ∀ᶠ N in atTop, sumWeakB2Lower ≤ truncatedB N 2 ∧ sumWeakB3Lower ≤ truncatedB N 3 ∧
      canonicalQuarticRawFirstMoment N ≤ sumWeakRawIUpper) :
    ∀ᶠ N in atTop, sumWeakGap ≤ quarticNormalizedResidueLP true N 0-quarticNormalizedResidueLP true N 2 := by
  filter_upwards [eventually_ge_atTop (3:ℕ),truncatedM_one_eventually_lower,hscalar] with N hN hM₁ h
  exact canonicalQuarticGrid_sum_gap_from_weakScalarBounds N hN hM₁ h.1 h.2.1 h.2.2

theorem canonicalQuarticGrid_sum_gap_from_ultraScalarBounds (N : ℕ) (hN:3 ≤ N)
    (hM₁ : (3:ℝ)/8 < truncatedM N 1)
    (hb : sumUltraB2Lower ≤ truncatedB N 2) (hc : sumUltraB3Lower ≤ truncatedB N 3)
    (hIcap : canonicalQuarticRawFirstMoment N ≤ sumUltraRawIUpper) :
    sumUltraGap ≤ quarticNormalizedResidueLP true N 0-quarticNormalizedResidueLP true N 2 := by
  obtain ⟨hboost,hmargin,hβ,hm,hK,_⟩ := sumUltraScalar_rational_caps
  rw [show sumUltraNuOutBar=sumNuOutBar from rfl] at hboost hmargin
  apply canonicalQuarticGrid_sum_gap_from_abstractBounds N hN hM₁ sumUltraBeta sumUltraKbar sumUltraMargin hβ hK hm
  · linarith
  · have hmin := min_le_min hb (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2))
    linarith
  · exact le_rfl

theorem actualQuartic_normalized_sum_ultra_eventual_grid_gap
    (hscalar : ∀ᶠ N in atTop, sumUltraB2Lower ≤ truncatedB N 2 ∧ sumUltraB3Lower ≤ truncatedB N 3 ∧
      canonicalQuarticRawFirstMoment N ≤ sumUltraRawIUpper) :
    ∀ᶠ N in atTop, sumUltraGap ≤ quarticNormalizedResidueLP true N 0-quarticNormalizedResidueLP true N 2 := by
  filter_upwards [eventually_ge_atTop (3:ℕ),truncatedM_one_eventually_lower,hscalar] with N hN hM₁ h
  exact canonicalQuarticGrid_sum_gap_from_ultraScalarBounds N hN hM₁ h.1 h.2.1 h.2.2

#print axioms canonicalQuarticSum_proxy_bridge
#print axioms canonicalQuarticGrid_sum_gap_from_abstractBounds
#print axioms canonicalQuarticGrid_sum_gap_from_scalarBounds
#print axioms actualQuartic_normalized_sum_eventual_grid_gap
#print axioms canonicalQuarticGrid_sum_gap_from_weakScalarBounds
#print axioms actualQuartic_normalized_sum_weak_eventual_grid_gap
#print axioms canonicalQuarticGrid_sum_gap_from_ultraScalarBounds
#print axioms actualQuartic_normalized_sum_ultra_eventual_grid_gap
end SineResonance
