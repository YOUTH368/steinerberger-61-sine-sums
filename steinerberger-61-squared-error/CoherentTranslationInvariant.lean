/- SPDX-License-Identifier: MIT -/
import CoherentEmpiricalFull
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology ENNReal BigOperators
namespace SineResonance
open QuarticProfiniteTransfer

/-- Addition of coherent residue vectors, performed at each finite modulus. -/
def coherentTranslate (a b:CoherentGrid) : CoherentGrid :=
  ⟨fun M=>a.val M+b.val M,by
    intro M N h
    have ha := a.compatible.2 M N h
    have hb := b.compatible.2 M N h
    change (a.val N).val%modulus M=(a.val M).val at ha
    change (b.val N).val%modulus M=(b.val M).val at hb
    change ((a.val N + b.val N).val % modulus M) = (a.val M+b.val M).val
    simp only [Fin.val_add]
    rw [Nat.mod_mod_of_dvd _ (modulus_dvd h),Nat.add_mod,ha,hb]⟩

theorem coherentTranslate_continuous (a:CoherentGrid) : Continuous (coherentTranslate a) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro M
  exact (continuous_of_discreteTopology : Continuous (fun b:Fin (modulus M)=>a.val M+b)).comp
    ((continuous_apply M).comp continuous_subtype_val)

theorem coherentTranslate_preimage_cylinder (a:CoherentGrid) (M:ℕ) (j:Fin (modulus M)) :
    coherentTranslate a ⁻¹' coherentCylinder M j = coherentCylinder M (j-a.val M) := by
  let : NeZero (modulus M) := ⟨(modulus_pos M).ne'⟩
  ext b
  change (a.val M+b.val M=j) ↔ b.val M=j-a.val M
  rw [add_comm]
  exact eq_sub_iff_add_eq.symm

/-- Every translation of the uniform coherent-residue probability law
is the same law. In particular the uniform law satisfies the defining
translation invariance of Haar probability on the inverse residue group. -/
theorem coherent_uniform_translation_invariant (ν:ProbabilityMeasure CoherentGrid)
    (hu:∀ M (j:Fin (modulus M)),
      (ν:Measure CoherentGrid).real (coherentCylinder M j)=(modulus M:ℝ)⁻¹)
    (a:CoherentGrid) :
    ν.map (coherentTranslate_continuous a).measurable.aemeasurable=ν := by
  apply coherent_uniform_probability_unique _ _ _ hu
  intro M j
  rw [measureReal_def,ProbabilityMeasure.map_apply' _
    (coherentTranslate_continuous a).measurable.aemeasurable (coherentCylinder_measurable M j)]
  rw [coherentTranslate_preimage_cylinder]
  exact hu M (j-a.val M)

#print axioms coherentTranslate_continuous
#print axioms coherentTranslate_preimage_cylinder
#print axioms coherent_uniform_translation_invariant
end SineResonance
