/- SPDX-License-Identifier: MIT -/
import QuarticProfiniteLimitMap
set_option warningAsError true
noncomputable section
open Filter Set Finset
open scoped Topology BigOperators
namespace QuarticProfiniteTransfer

/-- Every residue in one factorial grid is the projection of a coherent
residue assignment: take all residues of the same ordinary integer. -/
def coherentGridOfNat (n:ℕ) : CoherentGrid := ⟨residueGrid n, by
  intro M N h
  exact Nat.mod_mod_of_dvd _ (modulus_dvd h)⟩

theorem coherentGridOfNat_residue (M j:ℕ) (hj:j < modulus M) :
    (coherentGridOfNat j).residues M=j := Nat.mod_eq_of_lt hj
end QuarticProfiniteTransfer
namespace SineResonance
open SineSquareTail SineMovingRing SingleModeSuperquadratic QuarticProfiniteTransfer

def quarticFiniteResidueValues (M:ℕ) : Finset ℝ :=
  (Finset.range (modulus M)).image (quarticResidueValue M)

theorem quarticFiniteResidueValues_nonempty (M:ℕ) :
    (quarticFiniteResidueValues M).Nonempty := by
  refine ⟨quarticResidueValue M 0,mem_image.mpr ⟨0,mem_range.mpr (modulus_pos M),rfl⟩⟩

def quarticFiniteMin (M:ℕ) : ℝ :=
  (quarticFiniteResidueValues M).min' (quarticFiniteResidueValues_nonempty M)
def quarticFiniteMax (M:ℕ) : ℝ :=
  (quarticFiniteResidueValues M).max' (quarticFiniteResidueValues_nonempty M)

/-- The exact compact cluster set has minima and maxima. Both can be
approximated by optimizing the finite-order LP coefficients over the
finite residue grid, with the same explicit vanishing uniform tail. -/
theorem actualOriginalQuartic_profinite_extrema :
    ∃ A B:ℝ, A∈Set.range quarticProfiniteLimit ∧ B∈Set.range quarticProfiniteLimit ∧
      (∀ x∈Set.range quarticProfiniteLimit,A≤x ∧ x≤B) ∧
      ∀ M, |quarticFiniteMin M-A|≤quarticMajorantTail quarticActualMajorant M ∧
        |quarticFiniteMax M-B|≤quarticMajorantTail quarticActualMajorant M := by
  let T := Set.range quarticProfiniteLimit
  have hT : IsCompact T := isCompact_range quarticProfiniteLimit_continuous
  have hne : T.Nonempty := ⟨quarticProfiniteLimit (coherentGridOfNat 0),⟨coherentGridOfNat 0,rfl⟩⟩
  obtain ⟨A,hA,hmin⟩ := hT.exists_isMinOn hne continuous_id.continuousOn
  obtain ⟨B,hB,hmax⟩ := hT.exists_isMaxOn hne continuous_id.continuousOn
  obtain ⟨a,ha⟩ := hA
  obtain ⟨b,hb⟩ := hB
  refine ⟨A,B,⟨a,ha⟩,⟨b,hb⟩,fun x hx=>⟨hmin hx,hmax hx⟩,?_⟩
  intro M
  let ε := quarticMajorantTail quarticActualMajorant M
  have hval (r:CoherentGrid) :
      quarticResidueValue M (r.residues M) ∈ quarticFiniteResidueValues M := by
    exact mem_image.mpr ⟨r.residues M,mem_range.mpr (r.compatible.1 M),rfl⟩
  have hAnear := (quarticProfiniteLimit_spec a).2 M
  have hBnear := (quarticProfiniteLimit_spec b).2 M
  rw [ha] at hAnear
  rw [hb] at hBnear
  have hminUpper : quarticFiniteMin M≤quarticResidueValue M (a.residues M) :=
    Finset.min'_le _ _ (hval a)
  have hmaxLower : quarticResidueValue M (b.residues M)≤quarticFiniteMax M :=
    Finset.le_max' _ _ (hval b)
  have hminLower : A-ε≤quarticFiniteMin M := by
    obtain ⟨j,hj,hj'⟩ := mem_image.mp (Finset.min'_mem (quarticFiniteResidueValues M)
      (quarticFiniteResidueValues_nonempty M))
    have hnear := (quarticProfiniteLimit_spec (coherentGridOfNat j)).2 M
    rw [coherentGridOfNat_residue M j (mem_range.mp hj),hj'] at hnear
    have hlow := hmin (show quarticProfiniteLimit (coherentGridOfNat j)∈T by exact ⟨_,rfl⟩)
    change A ≤ quarticProfiniteLimit (coherentGridOfNat j) at hlow
    change |quarticProfiniteLimit (coherentGridOfNat j)-quarticFiniteMin M|≤ε at hnear
    have := (abs_le.mp hnear).2
    linarith
  have hmaxUpper : quarticFiniteMax M≤B+ε := by
    obtain ⟨j,hj,hj'⟩ := mem_image.mp (Finset.max'_mem (quarticFiniteResidueValues M)
      (quarticFiniteResidueValues_nonempty M))
    have hnear := (quarticProfiniteLimit_spec (coherentGridOfNat j)).2 M
    rw [coherentGridOfNat_residue M j (mem_range.mp hj),hj'] at hnear
    have hhigh := hmax (show quarticProfiniteLimit (coherentGridOfNat j)∈T by exact ⟨_,rfl⟩)
    change quarticProfiniteLimit (coherentGridOfNat j)≤B at hhigh
    change |quarticProfiniteLimit (coherentGridOfNat j)-quarticFiniteMax M|≤ε at hnear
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

#print axioms actualOriginalQuartic_profinite_extrema
end SineResonance
