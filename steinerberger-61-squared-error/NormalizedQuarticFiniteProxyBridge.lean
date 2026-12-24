/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticKRLPGAP
import ActualQuarticNormalizedGeneralSymmetry
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace SineResonance
open SineSquareTail SingleModeSuperquadratic NormalizedQuarticGap

def finitePhaseCorrection (S : Finset ℕ) (b : ℕ→ℝ) (Q h j : ℕ) : ℝ :=
  4*∑ m∈nonresonantModes S Q h,modeEvenCoefficient Q h j m*b m*
    (∫ y,finiteResProfile (resonantModes S Q h) b y^3*modeCos m y)

theorem quarticLocalCorrection_phase_decomposition (S : Finset ℕ) (b : ℕ→ℝ) (Q h j : ℕ)
    (hS : ∀m∈S,0<m) :
    quarticLocalCorrection S b Q h j= -resonantMass S b Q h/2-finitePhaseCorrection S b Q h j := by
  rw [quarticLocalCorrection_general S b Q h j hS]
  let f := fun m=>modeEvenCoefficient Q h j m*b m*
        (∫ y,finiteResProfile (resonantModes S Q h) b y^3*modeCos m y)
  have H : (∑ m∈S,f m)=(∑ m∈resonantModes S Q h,f m)+(∑ m∈nonresonantModes S Q h,f m) := by
    unfold resonantModes nonresonantModes
    exact (Finset.sum_filter_add_sum_filter_not S (fun m=>(m*h)%Q=0) f).symm
  change -4*(∑ m∈S,f m)=_
  rw [H]
  have hR : (∑ m∈resonantModes S Q h,f m)=(1/2:ℝ)*
      (∑ m∈resonantModes S Q h,b m*(∫ y,finiteResProfile (resonantModes S Q h) b y^3*modeCos m y)) := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro m hm
    have hh : (m*h)%Q=0 := (Finset.mem_filter.mp hm).2
    unfold f modeEvenCoefficient
    rw [if_pos hh]
    ring
  rw [hR,resonant_sum_eq_mass S b Q h hS]
  unfold finitePhaseCorrection
  change _ = -resonantMass S b Q h/2-4*(∑ m∈nonresonantModes S Q h,f m)
  ring

def finiteGridPhaseCorrection (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ) (r : ℝ) : ℝ :=
  finitePhaseCorrection S b Q (gridRootIndex Q r) j

def finiteGridAtomProbability (S : Finset ℕ) (b : ℕ→ℝ) (Q : ℕ) (r : ℝ) : ℝ :=
  gridAtomMass S b Q 4 r/gridTotalAtomMass S b Q 4

theorem finiteGridNormalized_phase_bridge (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ)
    (hS : ∀m∈S,0<m) (hM : 0<gridTotalAtomMass S b Q 4) (r : ℝ) :
    gridNormalizedMassCorrection S b Q j 4 r =
      proxyCoeff (rationalGrid Q) (finiteGridAtomProbability S b Q)
        (finiteGridPhaseCorrection S b Q j) (gridTotalAtomMass S b Q 4) r := by
  have h (x : ℝ) : gridMassCorrection S b Q j 4 x =
      -gridAtomMass S b Q 4 x/2-finiteGridPhaseCorrection S b Q j x := by
    rw [gridMassCorrection_quartic,gridAtomMass_eq_resonantMass]
    exact quarticLocalCorrection_phase_decomposition S b Q _ j hS
  unfold gridNormalizedMassCorrection proxyCoeff finiteGridAtomProbability
  simp_rw [h]
  rw [Finset.sum_sub_distrib,←Finset.sum_div,Finset.sum_neg_distrib]
  change _ = _
  rw [show (∑ x∈rationalGrid Q,gridAtomMass S b Q 4 x)=gridTotalAtomMass S b Q 4 from rfl]
  field_simp [hM.ne']
  ring

#print axioms quarticLocalCorrection_phase_decomposition
#print axioms finiteGridNormalized_phase_bridge
end SineResonance
