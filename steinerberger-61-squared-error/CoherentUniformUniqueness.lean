/- SPDX-License-Identifier: MIT -/
import CoherentEmpiricalLaw
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.Restrict
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology ENNReal BigOperators
namespace SineResonance
open QuarticProfiniteTransfer

theorem coherentCylinder_nesting {M N:ℕ} {j:Fin (modulus M)} {k:Fin (modulus N)}
    (hMN:M≤N) (hne:(coherentCylinder M j ∩ coherentCylinder N k).Nonempty) :
    coherentCylinder N k ⊆ coherentCylinder M j := by
  obtain ⟨a,ha,hb⟩ := hne
  intro b hb'
  change a.val M=j at ha
  change a.val N=k at hb
  change b.val N=k at hb'
  change b.val M=j
  have har := a.compatible.2 M N hMN
  have hbr := b.compatible.2 M N hMN
  change (a.val N).val%modulus M=(a.val M).val at har
  change (b.val N).val%modulus M=(b.val M).val at hbr
  rw [ha,hb] at har
  rw [hb',har] at hbr
  exact Fin.ext hbr.symm

def coherentCylinderFamily : Set (Set CoherentGrid) :=
  {S | S=Set.univ ∨ ∃ M j, S=coherentCylinder M j}

theorem coherentCylinderFamily_piSystem : IsPiSystem coherentCylinderFamily := by
  rintro U (rfl|⟨M,j,rfl⟩) V (rfl|⟨N,k,rfl⟩) hn
  · exact Or.inl (by simp)
  · exact Or.inr ⟨N,k,by simp⟩
  · exact Or.inr ⟨M,j,by simp⟩
  · rcases le_total M N with h|h
    · exact Or.inr ⟨N,k,inter_eq_right.mpr (coherentCylinder_nesting h hn)⟩
    · have hn' : (coherentCylinder N k ∩ coherentCylinder M j).Nonempty := by rwa [inter_comm]
      exact Or.inr ⟨M,j,inter_eq_left.mpr (coherentCylinder_nesting h hn')⟩

theorem coherentCylinder_measurable (M:ℕ) (j:Fin (modulus M)) :
    MeasurableSet (coherentCylinder M j) := by
  change MeasurableSet ((fun a:CoherentGrid=>a.val M) ⁻¹' {j})
  exact ((continuous_apply M).comp continuous_subtype_val).measurable (MeasurableSet.singleton _)

/-- One-coordinate cylinders alone generate the Borel σ-algebra of the
coherent inverse grid: arbitrary projection events are countable unions. -/
theorem coherentCylinderFamily_generate :
    (inferInstance:MeasurableSpace CoherentGrid)=MeasurableSpace.generateFrom coherentCylinderFamily := by
  change MeasurableSpace.comap (Subtype.val : CoherentGrid→ResidueGrid) MeasurableSpace.pi = _
  rw [MeasurableSpace.pi_eq_generateFrom_projections,MeasurableSpace.comap_generateFrom]
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro U ⟨P,⟨M,A,_,rfl⟩,rfl⟩
    have he : Subtype.val ⁻¹' (Function.eval M ⁻¹' A) =
        ⋃ j:A,coherentCylinder M j.val := by
      ext a
      constructor
      · intro ha
        exact mem_iUnion.mpr ⟨⟨a.val M,ha⟩,rfl⟩
      · intro ha
        obtain ⟨j,hj⟩ := mem_iUnion.mp ha
        change a.val M=j.val at hj
        change a.val M∈A
        rw [hj]
        exact j.property
    rw [he]
    apply MeasurableSet.iUnion
    intro j
    exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨M,j.val,rfl⟩)
  · apply MeasurableSpace.generateFrom_le
    intro S hS
    rcases hS with h|⟨M,j,rfl⟩
    · rw [h]
      exact MeasurableSet.univ
    · apply MeasurableSpace.measurableSet_generateFrom
      refine ⟨Function.eval M ⁻¹' {j},⟨M,{j},MeasurableSet.singleton _,rfl⟩,?_⟩
      rfl

/-- The cylinder-uniform probability on the coherent grid is unique.
This identifies the canonical inverse-limit uniform law without imposing
any independence on the four pushed-forward coordinates. -/
theorem coherent_uniform_probability_unique (ν μ:ProbabilityMeasure CoherentGrid)
    (hν:∀ M (j:Fin (modulus M)),
      (ν:Measure CoherentGrid).real (coherentCylinder M j)=(modulus M:ℝ)⁻¹)
    (hμ:∀ M (j:Fin (modulus M)),
      (μ:Measure CoherentGrid).real (coherentCylinder M j)=(modulus M:ℝ)⁻¹) :
    ν=μ := by
  apply ProbabilityMeasure.toMeasure_injective
  refine Measure.ext_of_generateFrom_of_iUnion coherentCylinderFamily (fun _ : ℕ=>Set.univ)
    coherentCylinderFamily_generate coherentCylinderFamily_piSystem ?_ ?_ ?_ ?_
  · ext x
    constructor
    · intro _; exact mem_univ x
    · intro _; exact mem_iUnion.mpr ⟨(0:ℕ),mem_univ x⟩
  · intro _
    exact Or.inl rfl
  · intro _
    exact measure_ne_top _ _
  · rintro S (rfl|⟨M,j,rfl⟩)
    · simp
    · exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
        ((hν M j).trans (hμ M j).symm)

#print axioms coherentCylinder_nesting
#print axioms coherentCylinderFamily_generate
#print axioms coherent_uniform_probability_unique
end SineResonance
