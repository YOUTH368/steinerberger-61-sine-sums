/- SPDX-License-Identifier: MIT -/
import QuarticNormalizedProfiniteClusterMap
import QuarticProfiniteExtrema
set_option warningAsError true
noncomputable section
open Filter Set Finset
open scoped Topology BigOperators
namespace SineSquareTail
open SineMovingRing SingleModeSuperquadratic QuarticProfiniteTransfer

def normalizedQuarticFiniteValues (sum:Bool) (M:ℕ) : Finset ℝ :=
  (Finset.range (modulus M)).image (quarticNormalizedResidueLP sum M)

theorem normalizedQuarticFiniteValues_nonempty (sum:Bool) (M:ℕ) :
    (normalizedQuarticFiniteValues sum M).Nonempty := by
  refine ⟨quarticNormalizedResidueLP sum M 0,mem_image.mpr ⟨0,mem_range.mpr (modulus_pos M),rfl⟩⟩

def normalizedQuarticFiniteMin (sum:Bool) (M:ℕ) : ℝ :=
  (normalizedQuarticFiniteValues sum M).min' (normalizedQuarticFiniteValues_nonempty sum M)
def normalizedQuarticFiniteMax (sum:Bool) (M:ℕ) : ℝ :=
  (normalizedQuarticFiniteValues sum M).max' (normalizedQuarticFiniteValues_nonempty sum M)

/-- The exact compact cluster set has minima and maxima. Both can be
approximated by optimizing the finite-order LP coefficients over the
finite residue grid, with the same explicit vanishing uniform tail. -/
theorem actualOriginalQuartic_normalized_profinite_extrema (sum:Bool) :
    ∃ A B:ℝ, A∈Set.range (quarticNormalizedProfiniteLimit sum) ∧ B∈Set.range (quarticNormalizedProfiniteLimit sum) ∧
      (∀ x∈Set.range (quarticNormalizedProfiniteLimit sum),A≤x ∧ x≤B) ∧
      ∀ M≥max normalizedQuarticCutoff.M₀ 1, |normalizedQuarticFiniteMin sum M-A|≤normalizedQuarticTail M ∧
        |normalizedQuarticFiniteMax sum M-B|≤normalizedQuarticTail M := by
  let T := Set.range (quarticNormalizedProfiniteLimit sum)
  have hT : IsCompact T := isCompact_range (quarticNormalizedProfiniteLimit_continuous sum)
  have hne : T.Nonempty := ⟨quarticNormalizedProfiniteLimit sum (coherentGridOfNat 0),⟨coherentGridOfNat 0,rfl⟩⟩
  obtain ⟨A,hA,hmin⟩ := hT.exists_isMinOn hne continuous_id.continuousOn
  obtain ⟨B,hB,hmax⟩ := hT.exists_isMaxOn hne continuous_id.continuousOn
  obtain ⟨a,ha⟩ := hA
  obtain ⟨b,hb⟩ := hB
  refine ⟨A,B,⟨a,ha⟩,⟨b,hb⟩,fun x hx=>⟨hmin hx,hmax hx⟩,?_⟩
  intro M hM
  let ε := normalizedQuarticTail M
  have hval (r:CoherentGrid) :
      quarticNormalizedResidueLP sum M (r.residues M) ∈ normalizedQuarticFiniteValues sum M := by
    exact mem_image.mpr ⟨r.residues M,mem_range.mpr (r.compatible.1 M),rfl⟩
  have hAnear := (quarticNormalizedProfiniteLimit_spec sum a).2 M hM
  have hBnear := (quarticNormalizedProfiniteLimit_spec sum b).2 M hM
  rw [ha] at hAnear
  rw [hb] at hBnear
  have hminUpper : normalizedQuarticFiniteMin sum M≤quarticNormalizedResidueLP sum M (a.residues M) :=
    Finset.min'_le _ _ (hval a)
  have hmaxLower : quarticNormalizedResidueLP sum M (b.residues M)≤normalizedQuarticFiniteMax sum M :=
    Finset.le_max' _ _ (hval b)
  have hminLower : A-ε≤normalizedQuarticFiniteMin sum M := by
    obtain ⟨j,hj,hj'⟩ := mem_image.mp (Finset.min'_mem (normalizedQuarticFiniteValues sum M)
      (normalizedQuarticFiniteValues_nonempty sum M))
    have hnear := (quarticNormalizedProfiniteLimit_spec sum (coherentGridOfNat j)).2 M hM
    rw [coherentGridOfNat_residue M j (mem_range.mp hj),hj'] at hnear
    have hlow := hmin (show quarticNormalizedProfiniteLimit sum (coherentGridOfNat j)∈T by exact ⟨_,rfl⟩)
    change A ≤ quarticNormalizedProfiniteLimit sum (coherentGridOfNat j) at hlow
    change |quarticNormalizedProfiniteLimit sum (coherentGridOfNat j)-normalizedQuarticFiniteMin sum M|≤ε at hnear
    have := (abs_le.mp hnear).2
    linarith
  have hmaxUpper : normalizedQuarticFiniteMax sum M≤B+ε := by
    obtain ⟨j,hj,hj'⟩ := mem_image.mp (Finset.max'_mem (normalizedQuarticFiniteValues sum M)
      (normalizedQuarticFiniteValues_nonempty sum M))
    have hnear := (quarticNormalizedProfiniteLimit_spec sum (coherentGridOfNat j)).2 M hM
    rw [coherentGridOfNat_residue M j (mem_range.mp hj),hj'] at hnear
    have hhigh := hmax (show quarticNormalizedProfiniteLimit sum (coherentGridOfNat j)∈T by exact ⟨_,rfl⟩)
    change quarticNormalizedProfiniteLimit sum (coherentGridOfNat j)≤B at hhigh
    change |quarticNormalizedProfiniteLimit sum (coherentGridOfNat j)-normalizedQuarticFiniteMax sum M|≤ε at hnear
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

#print axioms actualOriginalQuartic_normalized_profinite_extrema
end SineSquareTail
