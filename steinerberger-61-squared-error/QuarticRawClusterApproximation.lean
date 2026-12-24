/- SPDX-License-Identifier: MIT -/
import QuarticActualExtremaLimit
import QuarticOriginalSumOscillation
set_option warningAsError true
noncomputable section
open Filter Set Finset
open scoped Topology BigOperators
namespace SineResonance
open SineSquareTail SineMovingRing SingleModeSuperquadratic QuarticProfiniteTransfer

def actualQuarticRawClusterSet (sum : Bool) : Set ℝ :=
  {L | ∃ p : ℕ→ℕ, Tendsto p atTop atTop ∧
    Tendsto (fun k=>actualQuarticRawScaledMeasure sum (p k)) atTop (𝓝 L)}

def quarticRawProfiniteLimit (sum : Bool) (a : CoherentGrid) : ℝ :=
  if sum then quarticSumProfiniteLimit a else quarticProfiniteLimit a

def quarticRawResidueValue (sum : Bool) (M j : ℕ) : ℝ :=
  if sum then quarticSumResidueValue M j else quarticResidueValue M j

def quarticRawFiniteResidueValues (sum : Bool) (M : ℕ) : Finset ℝ :=
  (range (modulus M)).image (quarticRawResidueValue sum M)

theorem actualQuartic_raw_cluster_set (sum : Bool) :
    actualQuarticRawClusterSet sum=Set.range (quarticRawProfiniteLimit sum) := by
  cases sum
  · exact actualOriginalQuartic_measure_cluster_set
  · exact actualOriginalQuartic_sum_measure_cluster_set

theorem quarticRawProfiniteLimit_approx (sum : Bool) (a : CoherentGrid) (M : ℕ) :
    |quarticRawProfiniteLimit sum a-quarticRawResidueValue sum M (a.residues M)|≤
      quarticMajorantTail quarticActualMajorant M := by
  cases sum
  · exact (quarticProfiniteLimit_spec a).2 M
  · exact (quarticSumProfiniteLimit_spec a).2 M

/-- Two-sided approximation of the entire actual cluster set by the finite
LP-residue value set (a Hausdorff-type bound in the real line). Every
actual cluster value and every finite LP value have corresponding values
within the same explicit uniform tail. Applies to both raw BL budgets. -/
theorem actualQuartic_raw_cluster_finite_approx (sum : Bool) (M : ℕ) :
    (∀ L∈actualQuarticRawClusterSet sum, ∃ z∈quarticRawFiniteResidueValues sum M,
      |L-z|≤quarticMajorantTail quarticActualMajorant M) ∧
    (∀ z∈quarticRawFiniteResidueValues sum M, ∃ L∈actualQuarticRawClusterSet sum,
      |z-L|≤quarticMajorantTail quarticActualMajorant M) := by
  rw [actualQuartic_raw_cluster_set]
  constructor
  · rintro L ⟨a,rfl⟩
    refine ⟨quarticRawResidueValue sum M (a.residues M),?_,quarticRawProfiniteLimit_approx sum a M⟩
    exact mem_image.mpr ⟨a.residues M,mem_range.mpr (a.compatible.1 M),rfl⟩
  · intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    let a := coherentGridOfNat j
    refine ⟨quarticRawProfiniteLimit sum a,⟨a,rfl⟩,?_⟩
    have h := quarticRawProfiniteLimit_approx sum a M
    have he : a.residues M=j := coherentGridOfNat_residue M j (mem_range.mp hj)
    rw [he] at h
    rw [abs_sub_comm]
    exact h

theorem actualQuartic_raw_cluster_between (sum : Bool) (L : ℝ)
    (hL : L∈actualQuarticRawClusterSet sum) :
    liminf (actualQuarticRawScaledMeasure sum) atTop≤L ∧
      L≤limsup (actualQuarticRawScaledMeasure sum) atTop := by
  obtain ⟨p,hp,hlim⟩ := hL
  have h := actualQuartic_raw_eventual_finite_bounds sum 0 1 (by norm_num)
  have hLo : IsBoundedUnder (· ≥ ·) atTop (actualQuarticRawScaledMeasure sum) :=
    ⟨_,h.mono fun _ hn=>hn.1⟩
  have hHi : IsBoundedUnder (· ≤ ·) atTop (actualQuarticRawScaledMeasure sum) :=
    ⟨_,h.mono fun _ hn=>hn.2⟩
  constructor
  · apply liminf_le_of_le hLo
    intro b hb
    exact ge_of_tendsto hlim (hp.eventually hb)
  · apply le_limsup_of_le hHi
    intro b hb
    exact le_of_tendsto hlim (hp.eventually hb)

def actualQuarticRawClusterGap (sum : Bool) : ℝ :=
  if sum then canonicalQuarticSumGap else δ₄ sharpFourierWeight

theorem actualQuarticRawClusterGap_pos (sum : Bool) : 0<actualQuarticRawClusterGap sum := by
  cases sum
  · exact δ₄_pos _ (positive_sharpFourierWeight 1) (positive_sharpFourierWeight 2)
  · exact canonicalQuarticSumGap_pos

/-- Explicit positive lower bound on the gap between limsup and liminf for
both raw budgets; the two known factorial limits supply the witnesses. -/
theorem actualQuartic_raw_cluster_width (sum : Bool) :
    actualQuarticRawClusterGap sum≤
      limsup (actualQuarticRawScaledMeasure sum) atTop-liminf (actualQuarticRawScaledMeasure sum) atTop := by
  have hp : Tendsto (fun k:ℕ=>2*Nat.factorial k) atTop atTop := by
    apply tendsto_atTop_mono _ factorial_tendsto_atTop
    intro k
    omega
  have hq : Tendsto (fun k:ℕ=>2*Nat.factorial k-1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp hp
  cases sum
  · obtain ⟨A,B,hgap,hA,hB⟩ := actualOriginalQuartic_factorial_limits
    have hA' := actualQuartic_raw_cluster_between false A ⟨_,hp,hA⟩
    have hB' := actualQuartic_raw_cluster_between false B ⟨_,hq,hB⟩
    change δ₄ sharpFourierWeight≤_
    linarith [hA'.2,hB'.1]
  · obtain ⟨A,B,hgap,hA,hB⟩ := actualOriginalQuartic_raw_sumBL_factorial_limits
    have hA' := actualQuartic_raw_cluster_between true A ⟨_,hp,hA⟩
    have hB' := actualQuartic_raw_cluster_between true B ⟨_,hq,hB⟩
    change canonicalQuarticSumGap≤_
    linarith [hA'.2,hB'.1]

#print axioms actualQuartic_raw_cluster_set
#print axioms actualQuartic_raw_cluster_finite_approx
#print axioms actualQuartic_raw_cluster_between
#print axioms actualQuarticRawClusterGap_pos
#print axioms actualQuartic_raw_cluster_width
end SineResonance
