/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticFiniteProxyBridge
import ActualQuarticNormalizedShiftTransfer
import QuarticNormalizedActualExtrema
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace SineResonance
open SineSquareTail SineMovingRing Stein61 Stein61Rate SingleModeSuperquadratic NormalizedQuarticGap QuarticProfiniteTransfer

/-- Explicit positive weak-certificate gap. The stronger 2/5 cubic
certificate is not used; the independently certified 1/3 suffices. -/
def normalizedWeakGap : ℝ := gap (1/3)/Mbar

theorem normalizedWeakGap_pos : 0 < normalizedWeakGap :=
  div_pos gap_weak Mbar_pos

theorem normalizedWeakGap_gt : (1:ℝ)/4000000 < normalizedWeakGap := by
  unfold normalizedWeakGap
  apply (lt_div_iff₀ Mbar_pos).2
  norm_num [gap,Tbar,Bbar,Ebar,Obar,Mbar,L2,L3,min_def]

/-- The abstract finite LP proxy estimate has a uniform positive gap once
the exact rational bounds are available. The normalization mass must be
strictly positive and uniformly bounded above. -/
theorem normalized_proxy_weak_gap (s t : Finset ℝ) (ν B D : ℝ→ℝ) (b c M I : ℝ)
    (hs : proxySpecial⊆s) (h0 : 0∈s) (ht : t⊆s) (htd : Disjoint t proxySpecial)
    (hν : ∀r∈s,0≤ν r) (hνsum : (∑ r∈s,ν r)=1)
    (hB : ∀r∈s,0≤B r) (hb : L2≤b) (hc : L3 (1/3)≤c)
    (hM : 0<M) (hMbar : M≤Mbar) (hI : 0≤I)
    (hBs : B (1/2)=b ∧ B (1/3)=c ∧ B (2/3)=c)
    (hDs : D (1/2)=b ∧ D (1/3)= -c ∧ D (2/3)= -c)
    (hD : ∀r∈s, |D r|≤ B r+4*(if r∈t then B r else 0))
    (hBbar : (∑ r∈s,B r)≤Bbar) (hTbar : (∑ r∈t,B r)≤Tbar)
    (hEbar : originMean s ν≤Ebar) :
    normalizedWeakGap ≤ LPOptimal false s (proxyCoeff s ν B M) I -
      LPOptimal false s (proxyCoeff s ν D M) I := by
  let T := ∑ r∈t,B r
  let A := ∑ r∈s,B r
  let e := originMean s ν
  let K₀ := LPOptimal false s (proxyCoeff s ν B M) I
  let K₂ := LPOptimal false s (proxyCoeff s ν D M) I
  have hb0 : 0≤b := (by norm_num [L2] : 0≤L2).trans hb
  have hc0 : 0≤c := (by norm_num [L3] : 0≤L3 (1/3)).trans hc
  have hT0 : 0≤T := Finset.sum_nonneg (fun r hr=>hB r (ht hr))
  have hA0 : 0≤A := Finset.sum_nonneg hB
  have he0 : 0≤e := Finset.sum_nonneg (fun r hr=>mul_nonneg (hν r hr) (circleGap_bounds r).1)
  have hcomp := normalized_maxLP_proxy_gap s t ν B D b c M I hs h0 ht htd hν hνsum hB hb0 hc0 hM hI hBs hDs hD
  have hcomp' : min (4*c/3) (2*b/3)-2*T-(2*A+4*T)*e ≤ (K₀-K₂)*M :=
    (div_le_iff₀ hM).mp hcomp
  have hg := gap_lower_of_bounds b c T A e ((K₀-K₂)*M) 0 (1/3)
    hb hc hT0 hTbar hA0 hBbar he0 hEbar (by simpa only [sub_zero] using hcomp')
  have hd : gap (1/3)/M≤K₀-K₂ := (div_le_iff₀ hM).2 (by simpa only [sub_zero] using hg)
  unfold normalizedWeakGap
  exact (div_le_div_of_nonneg_left gap_weak.le hM hMbar).trans hd

/-- Transfer the finite canonical grid LP comparison from the explicit
phase corrections to the true fixed-residue normalized coefficients. -/
theorem canonical_normalized_grid_gap_of_bounds (N : ℕ) (t : Finset ℝ) (b c : ℝ)
    (hs : proxySpecial⊆rationalGrid (modulus N))
    (h0 : 0∈rationalGrid (modulus N)) (ht : t⊆rationalGrid (modulus N))
    (htd : Disjoint t proxySpecial)
    (hν : ∀ r∈rationalGrid (modulus N),
      0≤finiteGridAtomProbability (sharpPositivePrefix N) sharpFourierWeight (modulus N) r)
    (hνsum : (∑ r∈rationalGrid (modulus N),
      finiteGridAtomProbability (sharpPositivePrefix N) sharpFourierWeight (modulus N) r)=1)
    (hB : ∀ r∈rationalGrid (modulus N),
      0≤finiteGridPhaseCorrection (sharpPositivePrefix N) sharpFourierWeight (modulus N) 0 r)
    (hb : L2≤b) (hc : L3 (1/3)≤c)
    (hM : 0 < gridTotalAtomMass (sharpPositivePrefix N) sharpFourierWeight (modulus N) 4)
    (hMbar : gridTotalAtomMass (sharpPositivePrefix N) sharpFourierWeight (modulus N) 4≤Mbar)
    (hI : 0≤∑ r∈rationalGrid (modulus N),
      gridNormalizedFirstMoment (sharpPositivePrefix N) sharpFourierWeight (modulus N) 4 r)
    (hBs : let B := finiteGridPhaseCorrection (sharpPositivePrefix N) sharpFourierWeight (modulus N) 0
      B (1/2)=b ∧ B (1/3)=c ∧ B (2/3)=c)
    (hDs : let D := finiteGridPhaseCorrection (sharpPositivePrefix N) sharpFourierWeight (modulus N) 2
      D (1/2)=b ∧ D (1/3)= -c ∧ D (2/3)= -c)
    (hD : ∀ r∈rationalGrid (modulus N),
      |finiteGridPhaseCorrection (sharpPositivePrefix N) sharpFourierWeight (modulus N) 2 r|≤
        finiteGridPhaseCorrection (sharpPositivePrefix N) sharpFourierWeight (modulus N) 0 r+
          4*(if r∈t then finiteGridPhaseCorrection (sharpPositivePrefix N) sharpFourierWeight (modulus N) 0 r else 0))
    (hBbar : (∑ r∈rationalGrid (modulus N),
      finiteGridPhaseCorrection (sharpPositivePrefix N) sharpFourierWeight (modulus N) 0 r)≤Bbar)
    (hTbar : (∑ r∈t,
      finiteGridPhaseCorrection (sharpPositivePrefix N) sharpFourierWeight (modulus N) 0 r)≤Tbar)
    (hEbar : originMean (rationalGrid (modulus N))
      (finiteGridAtomProbability (sharpPositivePrefix N) sharpFourierWeight (modulus N))≤Ebar) :
    normalizedWeakGap ≤ quarticNormalizedResidueLP false N 0 - quarticNormalizedResidueLP false N 2 := by
  have hS : ∀ m∈sharpPositivePrefix N,0 < m :=
    fun m hm=>(sharpPositivePrefix_mem N m).1 hm |>.1
  have hcomp := normalized_proxy_weak_gap _ t _ _ _ b c _ _ hs h0 ht htd
    hν hνsum hB hb hc hM hMbar hI hBs hDs hD hBbar hTbar hEbar
  unfold quarticNormalizedResidueLP
  simp_rw [show 2*Nat.factorial N=modulus N from rfl]
  have hbridge (j:ℕ) : gridNormalizedMassCorrection (sharpPositivePrefix N) sharpFourierWeight (modulus N) j 4 =
      proxyCoeff (rationalGrid (modulus N)) (finiteGridAtomProbability (sharpPositivePrefix N) sharpFourierWeight (modulus N))
        (finiteGridPhaseCorrection (sharpPositivePrefix N) sharpFourierWeight (modulus N) j)
        (gridTotalAtomMass (sharpPositivePrefix N) sharpFourierWeight (modulus N) 4) := by
    funext r
    exact finiteGridNormalized_phase_bridge _ _ _ j hS hM r
  rw [hbridge 0,hbridge 2]
  exact hcomp

/-- The actual fixed shift 0 and 2 probability-normalized max-BL laws
have strictly distinct factorial subsequential coefficients if the
eventual finite grid comparison is established. -/
theorem actualQuartic_normalized_max_distinct_of_eventual_grid_gap
    (hgap : ∀ᶠ N in atTop, normalizedWeakGap ≤
      quarticNormalizedResidueLP false N 0 - quarticNormalizedResidueLP false N 2) :
    (∃ A B : ℝ,normalizedWeakGap≤A-B ∧
      Tendsto (fun k=>actualQuarticNormalizedScaledMeasure false (2*Nat.factorial k)) atTop (𝓝 A) ∧
      Tendsto (fun k=>actualQuarticNormalizedScaledMeasure false (2*Nat.factorial k+2)) atTop (𝓝 B)) ∧
    ¬∃ L : ℝ,Tendsto (actualQuarticNormalizedScaledMeasure false) atTop (𝓝 L) := by
  obtain ⟨A,B,hAB,hA,hB⟩ := quarticNormalized_factorial_fixed_shift_gap false 0 2 normalizedWeakGap hgap
  have hA' : Tendsto (fun k=>actualQuarticNormalizedScaledMeasure false (2*Nat.factorial k)) atTop (𝓝 A) := by
    simpa [actualQuarticNormalizedScaledMeasure] using hA
  have hB' : Tendsto (fun k=>actualQuarticNormalizedScaledMeasure false (2*Nat.factorial k+2)) atTop (𝓝 B) := by
    simpa [actualQuarticNormalizedScaledMeasure] using hB
  refine ⟨⟨A,B,hAB,hA',hB'⟩,?_⟩
  rintro ⟨L,hL⟩
  have hAL := tendsto_nhds_unique hA' (by simpa only [Function.comp_def,add_zero] using hL.comp (QuarticProfiniteTransfer.factorial_fixed_shift_tendsto 0))
  have hBL := tendsto_nhds_unique hB' (hL.comp (QuarticProfiniteTransfer.factorial_fixed_shift_tendsto 2))
  linarith [normalizedWeakGap_pos]

#print axioms normalizedWeakGap_gt
#print axioms normalized_proxy_weak_gap
#print axioms canonical_normalized_grid_gap_of_bounds
#print axioms actualQuartic_normalized_max_distinct_of_eventual_grid_gap
end SineResonance
