/- SPDX-License-Identifier: MIT -/
import QuarticSumProfiniteClusterMap
import QuarticProfiniteExtrema
set_option warningAsError true
noncomputable section
open Filter Set Finset
open scoped Topology BigOperators
namespace SineResonance
open SineSquareTail SineMovingRing SingleModeSuperquadratic QuarticProfiniteTransfer

def quarticSumFiniteResidueValues (M:ℕ) : Finset ℝ :=
  (Finset.range (modulus M)).image (quarticSumResidueValue M)

theorem quarticSumFiniteResidueValues_nonempty (M:ℕ) :
    (quarticSumFiniteResidueValues M).Nonempty := by
  refine ⟨quarticSumResidueValue M 0,mem_image.mpr ⟨0,mem_range.mpr (modulus_pos M),rfl⟩⟩

def quarticSumFiniteMin (M:ℕ) : ℝ :=
  (quarticSumFiniteResidueValues M).min' (quarticSumFiniteResidueValues_nonempty M)
def quarticSumFiniteMax (M:ℕ) : ℝ :=
  (quarticSumFiniteResidueValues M).max' (quarticSumFiniteResidueValues_nonempty M)

/-- The exact compact cluster set has minima and maxima. Both can be
approximated by optimizing the finite-order LP coefficients over the
finite residue grid, with the same explicit vanishing uniform tail. -/
theorem actualOriginalQuartic_sum_profinite_extrema :
    ∃ A B:ℝ, A∈Set.range quarticSumProfiniteLimit ∧ B∈Set.range quarticSumProfiniteLimit ∧
      (∀ x∈Set.range quarticSumProfiniteLimit,A≤x ∧ x≤B) ∧
      ∀ M, |quarticSumFiniteMin M-A|≤quarticMajorantTail quarticActualMajorant M ∧
        |quarticSumFiniteMax M-B|≤quarticMajorantTail quarticActualMajorant M := by
  let T := Set.range quarticSumProfiniteLimit
  have hT : IsCompact T := isCompact_range quarticSumProfiniteLimit_continuous
  have hne : T.Nonempty := ⟨quarticSumProfiniteLimit (coherentGridOfNat 0),⟨coherentGridOfNat 0,rfl⟩⟩
  obtain ⟨A,hA,hmin⟩ := hT.exists_isMinOn hne continuous_id.continuousOn
  obtain ⟨B,hB,hmax⟩ := hT.exists_isMaxOn hne continuous_id.continuousOn
  obtain ⟨a,ha⟩ := hA
  obtain ⟨b,hb⟩ := hB
  refine ⟨A,B,⟨a,ha⟩,⟨b,hb⟩,fun x hx=>⟨hmin hx,hmax hx⟩,?_⟩
  intro M
  let ε := quarticMajorantTail quarticActualMajorant M
  have hval (r:CoherentGrid) :
      quarticSumResidueValue M (r.residues M) ∈ quarticSumFiniteResidueValues M := by
    exact mem_image.mpr ⟨r.residues M,mem_range.mpr (r.compatible.1 M),rfl⟩
  have hAnear := (quarticSumProfiniteLimit_spec a).2 M
  have hBnear := (quarticSumProfiniteLimit_spec b).2 M
  rw [ha] at hAnear
  rw [hb] at hBnear
  have hminUpper : quarticSumFiniteMin M≤quarticSumResidueValue M (a.residues M) :=
    Finset.min'_le _ _ (hval a)
  have hmaxLower : quarticSumResidueValue M (b.residues M)≤quarticSumFiniteMax M :=
    Finset.le_max' _ _ (hval b)
  have hminLower : A-ε≤quarticSumFiniteMin M := by
    obtain ⟨j,hj,hj'⟩ := mem_image.mp (Finset.min'_mem (quarticSumFiniteResidueValues M)
      (quarticSumFiniteResidueValues_nonempty M))
    have hnear := (quarticSumProfiniteLimit_spec (coherentGridOfNat j)).2 M
    rw [coherentGridOfNat_residue M j (mem_range.mp hj),hj'] at hnear
    have hlow := hmin (show quarticSumProfiniteLimit (coherentGridOfNat j)∈T by exact ⟨_,rfl⟩)
    change A ≤ quarticSumProfiniteLimit (coherentGridOfNat j) at hlow
    change |quarticSumProfiniteLimit (coherentGridOfNat j)-quarticSumFiniteMin M|≤ε at hnear
    have := (abs_le.mp hnear).2
    linarith
  have hmaxUpper : quarticSumFiniteMax M≤B+ε := by
    obtain ⟨j,hj,hj'⟩ := mem_image.mp (Finset.max'_mem (quarticSumFiniteResidueValues M)
      (quarticSumFiniteResidueValues_nonempty M))
    have hnear := (quarticSumProfiniteLimit_spec (coherentGridOfNat j)).2 M
    rw [coherentGridOfNat_residue M j (mem_range.mp hj),hj'] at hnear
    have hhigh := hmax (show quarticSumProfiniteLimit (coherentGridOfNat j)∈T by exact ⟨_,rfl⟩)
    change quarticSumProfiniteLimit (coherentGridOfNat j)≤B at hhigh
    change |quarticSumProfiniteLimit (coherentGridOfNat j)-quarticSumFiniteMax M|≤ε at hnear
    have := (abs_le.mp hnear).1
    linarith
  constructor <;> apply abs_le.mpr
  · constructor
    · linarith
    · have := (abs_le.mp hAnear).1
      linarith
  · constructor
    · have := (abs_le.mp hBnear).2
      linarith
    · linarith

#print axioms actualOriginalQuartic_sum_profinite_extrema
end SineResonance
