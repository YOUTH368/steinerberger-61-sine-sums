/- SPDX-License-Identifier: MIT -/
import QuarticSharpClusterRate
import ActualQuarticNormalizedFactorialComplete
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace SineSquareTail
open SineMovingRing SineGeneralP SingleModeSuperquadratic SineResonance QuarticProfiniteTransfer

def normalizedQuarticExplicitDelta : ℝ := actualQuarticAtomTest quarticOne/4

theorem normalizedQuarticExplicitDelta_pos : 0<normalizedQuarticExplicitDelta := by
  unfold normalizedQuarticExplicitDelta
  linarith [quarticFullAtomMass_pos]

theorem quarticRawC_nonneg : 0≤quarticRawC := by
  unfold quarticRawC
  apply tsum_nonneg
  intro z
  rw [quarticActualCoeff_eq_quartetCoeff]
  exact quartetWeightedMajorant_nonneg z

theorem quarticAtomB_nonneg : 0≤quarticAtomB := by
  unfold quarticAtomB
  exact tsum_nonneg (fun z=>mul_nonneg (quarticActualCoeff_nonneg z) (quarticAtomMajorant_nonneg z))

def normalizedQuarticExplicitK : ℝ :=
  let δ := normalizedQuarticExplicitDelta
  let C := quarticRawC
  let B := quarticAtomB
  (1+(C+B)/δ+B*C/δ^2)/δ+(C+B*C/δ)/δ^2

theorem normalizedQuarticExplicitK_nonneg : 0≤normalizedQuarticExplicitK := by
  unfold normalizedQuarticExplicitK
  have hδ := normalizedQuarticExplicitDelta_pos
  have hC := quarticRawC_nonneg
  have hB := quarticAtomB_nonneg
  positivity

/-- A quantitative version of the exact already verified normalization
perturbation, with an explicit analytic constant and direct mass-gap
thresholds, not a choice of an existential K. -/
theorem actualQuartic_normalized_test_cutoff_explicit_sharp (n M : ℕ)
    (hn2 : 2≤n) (hnm : quarticRawC/(n:ℝ)<normalizedQuarticExplicitDelta)
    (hmm : quarticH M<normalizedQuarticExplicitDelta)
    (ψ : ℝ→ℝ) (hc : Continuous ψ) (hper : Function.Periodic ψ 1)
    (hG : ∀x,|ψ x|≤1) (hL : ∀x y,|ψ x-ψ y|≤|x-y|) :
    |quarticNormalizedScaled n ψ-quarticNormalizedPrefixScaled n M ψ|≤
      normalizedQuarticExplicitK*quarticH M := by
  let δ := actualQuarticAtomTest quarticOne/4
  let C := quarticRawC
  let B := quarticAtomB
  have hδ : 0<δ := normalizedQuarticExplicitDelta_pos
  change quarticRawC/(n:ℝ)<δ at hnm
  change quarticH M<δ at hmm
  have htails := quarticH_bounds M
  have hg : quarticMajorantTail quarticActualMajorant M≤quarticH M := by unfold quarticH; linarith [htails.2]
  have hg' : quarticMajorantTail quarticAtomMajorant M≤quarticH M := by unfold quarticH; linarith [htails.1]
  have hA := quartic_density_mass_gap n hn2
  have hA' := quartic_prefix_mass_gap n M hn2
  have hB := quartic_atom_cutoff M quarticOne quarticOne_cont quarticOne_per quarticOne_bound quarticOne_lip
  have hD := quartic_density_cutoff_mass n M hn2
  have hδeq : 4*δ=actualQuarticAtomTest quarticOne := by unfold δ; ring
  have ha : δ≤actualQuarticDensityTest n quarticOne := by linarith [(abs_le.mp hA).1]
  have hb : δ≤actualQuarticAtomTest quarticOne := by linarith
  have hb' : δ≤actualQuarticPrefixAtomTest M quarticOne := by linarith [(abs_le.mp hB).2]
  have ha' : δ≤actualQuarticPrefixDensityTest n M quarticOne := by linarith [(abs_le.mp hB).2,(abs_le.mp hA').1]
  rw [quartic_normalized_identity n ψ (hδ.trans_le ha).ne' (hδ.trans_le hb).ne',
    quartic_normalized_prefix_identity n M ψ (hδ.trans_le ha').ne' (hδ.trans_le hb').ne']
  have h := normalized_scaled_diff_perturbation
    (quarticActualScaledDiff n ψ) (quarticPrefixScaledDiff n M ψ)
    (quarticActualScaledDiff n quarticOne) (quarticPrefixScaledDiff n M quarticOne)
    (actualQuarticAtomTest ψ) (actualQuarticPrefixAtomTest M ψ)
    (actualQuarticDensityTest n quarticOne) (actualQuarticPrefixDensityTest n M quarticOne)
    (actualQuarticAtomTest quarticOne) (actualQuarticPrefixAtomTest M quarticOne)
    δ C B (quarticH M) hδ ha ha' hb hb'
    (quartic_prefix_scaled_uniform_bound n M hn2 ψ hc hper hG hL)
    (quartic_full_scaled_uniform_bound n hn2 quarticOne quarticOne_cont quarticOne_per quarticOne_bound quarticOne_lip)
    (quartic_prefix_scaled_uniform_bound n M hn2 quarticOne quarticOne_cont quarticOne_per quarticOne_bound quarticOne_lip)
    (quartic_prefix_atom_uniform_bound M ψ hc hper hG hL)
    ((actualQuartic_full_scaled_cutoff n M hn2 ψ hc hper hG hL).trans hg)
    ((actualQuartic_full_scaled_cutoff n M hn2 quarticOne quarticOne_cont quarticOne_per quarticOne_bound quarticOne_lip).trans hg)
    ((quartic_atom_cutoff M ψ hc hper hG hL).trans hg') hD (hB.trans hg')
  refine h.trans_eq ?_
  unfold normalizedQuarticExplicitK normalizedQuarticExplicitDelta
  unfold δ C B
  ring

/-- Choice-independent explicit bound for the unnormalised cutoff contribution. -/
def normalizedQuarticExplicitH (M : ℕ) : ℝ :=
  (8*(quartetTailRateBase+quartetLimitConst)*(26:ℝ)^3)*
    ((M:ℝ)+1)^(-1/3:ℝ)*(13+4*Real.log ((M:ℝ)+1))

theorem normalizedQuarticExplicitH_le (M : ℕ) :
    quarticH M ≤ normalizedQuarticExplicitH M :=
  actualQuartic_H_sharp_rate M

/-- Choice-independent analytic coefficient; neither the cutoff constant
nor its threshold is extracted from an existential cutoff. -/
def normalizedQuarticExplicitError (M : ℕ) : ℝ :=
  normalizedQuarticExplicitK * normalizedQuarticExplicitH M

theorem normalizedQuarticExplicitError_nonneg (M : ℕ) :
    0 ≤ normalizedQuarticExplicitError M := by
  unfold normalizedQuarticExplicitError normalizedQuarticExplicitH
  have hC := quartetTailRateBase_nonneg
  have hL := quartetLimitConst_nonneg
  have hK := normalizedQuarticExplicitK_nonneg
  have hlog := Real.log_nonneg (show 1≤(M:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) M])
  positivity

theorem actualQuartic_normalized_norm_cutoff_explicit_sharp (sum : Bool) (n M : ℕ)
    (hn : 2≤n) (hnm : quarticRawC/(n:ℝ)<normalizedQuarticExplicitDelta)
    (hMm : normalizedQuarticExplicitH M<normalizedQuarticExplicitDelta) :
    |BLSequenceNorm sum quarticNormalizedScaled n-
      BLSequenceNorm sum (fun k=>quarticNormalizedPrefixScaled k M) n|≤
      normalizedQuarticExplicitError M := by
  have hmm := (normalizedQuarticExplicitH_le M).trans_lt hMm
  have h : |BLSequenceNorm sum quarticNormalizedScaled n-
      BLSequenceNorm sum (fun k=>quarticNormalizedPrefixScaled k M) n|≤
      normalizedQuarticExplicitK*quarticH M := by
    apply BLSequenceNorm_perturbation
    · exact quarticPrefixNormalized_BddAbove sum n M hn
    · intro G L ψ hA
      obtain ⟨⟨_,_,hG,hL,_⟩,hc,hper,hb,hLip⟩ := hA
      exact actualQuartic_normalized_test_cutoff_explicit_sharp n M hn hnm hmm ψ hc hper
        (fun x=>(hb x).trans hG)
        (fun x y=>(hLip x y).trans (mul_le_of_le_one_left (abs_nonneg _) hL))
  calc
    _≤normalizedQuarticExplicitK*quarticH M := h
    _≤normalizedQuarticExplicitK*(normalizedQuarticExplicitH M) :=
      mul_le_mul_of_nonneg_left (normalizedQuarticExplicitH_le M) normalizedQuarticExplicitK_nonneg
    _=_ := by unfold normalizedQuarticExplicitError; ring

/-- Actual normalized limit cylinder errors with the analytic formula
constant and a direct effective cutoff-size threshold. -/
theorem quarticNormalizedProfiniteLimit_explicit_sharp_approx (sum : Bool) (a : CoherentGrid)
    (M : ℕ) (hM : 1≤M)
    (hMm : normalizedQuarticExplicitH M<normalizedQuarticExplicitDelta) :
    |quarticNormalizedProfiniteLimit sum a-quarticNormalizedResidueLP sum M (a.residues M)|≤
      normalizedQuarticExplicitError M := by
  let p := representative a.residues
  have hp := representative_tendsto a.residues
  have hL : Tendsto (fun k=>BLSequenceNorm sum quarticNormalizedScaled (p k)) atTop
      (𝓝 (quarticNormalizedProfiniteLimit sum a)) := by
    apply (quarticNormalizedProfiniteLimit_spec sum a).1.congr'
    filter_upwards [hp.eventually (eventually_ge_atTop (2:ℕ))] with k hk
    exact (quarticNormalized_genuine_periodic_norm_eq sum _ hk).symm
  have hG : Tendsto (fun k=>BLSequenceNorm sum (fun n=>quarticNormalizedPrefixScaled n M) (p k)) atTop
      (𝓝 (quarticNormalizedResidueLP sum M (a.residues M))) := by
    apply stabilized_residue_limit _ p (modulus M) (a.residues M) _
      (modulus_pos M) hp (representative_residue a.residues a.compatible M)
    exact quarticNormalizedPrefix_residue_limit sum M (a.residues M) hM
  have hmass : Tendsto (fun n : ℕ=>quarticRawC/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hcut : ∀ᶠ k in atTop, |BLSequenceNorm sum quarticNormalizedScaled (p k)-
      BLSequenceNorm sum (fun n=>quarticNormalizedPrefixScaled n M) (p k)|≤
        normalizedQuarticExplicitError M := by
    filter_upwards [hp.eventually (eventually_ge_atTop (2:ℕ)),
      hp.eventually (hmass.eventually_lt_const normalizedQuarticExplicitDelta_pos)] with k hk hkm
    exact actualQuartic_normalized_norm_cutoff_explicit_sharp sum (p k) M hk hkm hMm
  exact le_of_tendsto ((hL.sub hG).abs) hcut

/-- The full normalized compact actual cluster set is approximated in
both directions by finite LP values, with an explicit analytic constant
and explicit cutoff-size threshold, for both norm budgets. -/
theorem actualQuartic_normalized_cluster_finite_explicit_sharp_approx (sum : Bool) (M : ℕ)
    (hM : 1≤M)
    (hMm : normalizedQuarticExplicitH M<normalizedQuarticExplicitDelta) :
    (∀ L∈actualQuarticNormalizedClusterSet sum,∃ z∈normalizedQuarticFiniteValues sum M,
      |L-z|≤normalizedQuarticExplicitError M) ∧
    (∀ z∈normalizedQuarticFiniteValues sum M,∃ L∈actualQuarticNormalizedClusterSet sum,
      |z-L|≤normalizedQuarticExplicitError M) := by
  rw [actualQuartic_normalized_cluster_set]
  constructor
  · rintro L ⟨a,rfl⟩
    refine ⟨quarticNormalizedResidueLP sum M (a.residues M),?_,
      quarticNormalizedProfiniteLimit_explicit_sharp_approx sum a M hM hMm⟩
    exact mem_image.mpr ⟨a.residues M,mem_range.mpr (a.compatible.1 M),rfl⟩
  · intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    let a := coherentGridOfNat j
    refine ⟨quarticNormalizedProfiniteLimit sum a,⟨a,rfl⟩,?_⟩
    have h := quarticNormalizedProfiniteLimit_explicit_sharp_approx sum a M hM hMm
    have he : a.residues M=j := coherentGridOfNat_residue M j (mem_range.mp hj)
    rw [he] at h
    rw [abs_sub_comm]
    exact h

/-- Exact liminf and limsup of normalized p4 are approximated by explicit
finite-mode LP extrema with the analytic formula constant. -/
theorem actualQuartic_normalized_extrema_explicit_sharp_approx (sum : Bool) (M : ℕ)
    (hM : 1≤M)
    (hMm : normalizedQuarticExplicitH M<normalizedQuarticExplicitDelta) :
    |normalizedQuarticFiniteMin sum M-liminf (actualQuarticNormalizedScaledMeasure sum) atTop|≤
      normalizedQuarticExplicitError M ∧
    |normalizedQuarticFiniteMax sum M-limsup (actualQuarticNormalizedScaledMeasure sum) atTop|≤
      normalizedQuarticExplicitError M := by
  let e := normalizedQuarticExplicitError M
  let A := liminf (actualQuarticNormalizedScaledMeasure sum) atTop
  let B := limsup (actualQuarticNormalizedScaledMeasure sum) atTop
  obtain ⟨hA,hB⟩ := (actualQuartic_normalized_exact_liminf_limsup sum).2
  obtain ⟨h1,h2⟩ := actualQuartic_normalized_cluster_finite_explicit_sharp_approx sum M hM hMm
  obtain ⟨a,ha,ha'⟩ := h1 A hA
  obtain ⟨b,hb,hb'⟩ := h1 B hB
  obtain ⟨L,hL,hL'⟩ := h2 (normalizedQuarticFiniteMin sum M)
    (min'_mem (normalizedQuarticFiniteValues sum M) (normalizedQuarticFiniteValues_nonempty sum M))
  obtain ⟨U,hU,hU'⟩ := h2 (normalizedQuarticFiniteMax sum M)
    (max'_mem (normalizedQuarticFiniteValues sum M) (normalizedQuarticFiniteValues_nonempty sum M))
  have hlow := (actualQuartic_normalized_cluster_between sum L hL).1
  have hupp := (actualQuartic_normalized_cluster_between sum U hU).2
  have hmin : normalizedQuarticFiniteMin sum M≤a := min'_le _ _ ha
  have hmax : b≤normalizedQuarticFiniteMax sum M := le_max' _ _ hb
  change |normalizedQuarticFiniteMin sum M-A|≤e ∧ |normalizedQuarticFiniteMax sum M-B|≤e
  obtain ⟨ha1,ha2⟩ := abs_le.mp ha'
  obtain ⟨hb1,hb2⟩ := abs_le.mp hb'
  obtain ⟨hL1,hL2⟩ := abs_le.mp hL'
  obtain ⟨hU1,hU2⟩ := abs_le.mp hU'
  constructor <;> apply abs_le.mpr <;> constructor <;> dsimp [A,B,e] at * <;> linarith

/-- Same-cylinder modulus with the explicit mass-gap threshold and
choice-independent error, in either normalized BL budget. -/
theorem actualQuartic_normalized_cluster_explicit_sharp_modulus
    (sum : Bool) (a b : CoherentGrid) (M : ℕ) (hM : 1≤M)
    (hMm : normalizedQuarticExplicitH M<normalizedQuarticExplicitDelta)
    (he : a.residues M=b.residues M) :
    |quarticNormalizedProfiniteLimit sum a-quarticNormalizedProfiniteLimit sum b|≤
      2*normalizedQuarticExplicitError M := by
  have ha := quarticNormalizedProfiniteLimit_explicit_sharp_approx sum a M hM hMm
  have hb := quarticNormalizedProfiniteLimit_explicit_sharp_approx sum b M hM hMm
  rw [he] at ha
  have htri := abs_sub_le (quarticNormalizedProfiniteLimit sum a)
    (quarticNormalizedResidueLP sum M (b.residues M)) (quarticNormalizedProfiniteLimit sum b)
  rw [abs_sub_comm (quarticNormalizedResidueLP sum M (b.residues M))
    (quarticNormalizedProfiniteLimit sum b)] at htri
  linarith

#print axioms actualQuartic_normalized_cluster_explicit_sharp_modulus
#print axioms actualQuartic_normalized_test_cutoff_explicit_sharp
#print axioms actualQuartic_normalized_norm_cutoff_explicit_sharp
#print axioms quarticNormalizedProfiniteLimit_explicit_sharp_approx
#print axioms actualQuartic_normalized_cluster_finite_explicit_sharp_approx
#print axioms actualQuartic_normalized_extrema_explicit_sharp_approx
end SineSquareTail
