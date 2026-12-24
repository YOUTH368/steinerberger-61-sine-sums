/- SPDX-License-Identifier: MIT -/
import ActualFiniteModeAtomPositivity
import ActualQuarticGridMaxGap
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory Finset
open scoped Topology BigOperators
namespace SingleModeSuperquadratic

/-- Negating every signed root correction leaves the limiting BL LP
unchanged: the feasible root values are closed under sign inversion,
while the transport-moment objective is unchanged. -/
theorem LPOptimal_eq_of_c_neg (sum : Bool) (s : Finset ℝ) (c d : ℝ→ℝ) (I : ℝ)
    (h : ∀ r∈s,d r= -c r) : LPOptimal sum s c I=LPOptimal sum s d I := by
  have hvalues : LPValues sum s c I=LPValues sum s d I := by
    ext z
    constructor
    · rintro ⟨G,L,v,⟨hB,hv,hLip⟩,rfl⟩
      refine ⟨G,L,fun r=> -v r,⟨hB,?_,?_⟩,?_⟩
      · intro r hr; simpa only [abs_neg] using hv r hr
      · intro r hr t ht
        simpa only [neg_sub_neg,abs_sub_comm] using hLip r hr t ht
      · unfold rootObjective
        congr 1
        apply Finset.sum_congr rfl
        intro r hr
        rw [h r hr]
        ring
    · rintro ⟨G,L,v,⟨hB,hv,hLip⟩,rfl⟩
      refine ⟨G,L,fun r=> -v r,⟨hB,?_,?_⟩,?_⟩
      · intro r hr; simpa only [abs_neg] using hv r hr
      · intro r hr t ht
        simpa only [neg_sub_neg,abs_sub_comm] using hLip r hr t ht
      · unfold rootObjective
        congr 1
        apply Finset.sum_congr rfl
        intro r hr
        rw [h r hr]
        ring
  unfold LPOptimal
  rw [hvalues]
#print axioms LPOptimal_eq_of_c_neg
end SingleModeSuperquadratic
namespace SineResonance
open SineSquareTail SingleModeSuperquadratic

theorem gridAtomMass_eq_resonantMass (S : Finset ℕ) (b : ℕ→ℝ) (Q : ℕ) (r : ℝ) :
    gridAtomMass S b Q 4 r=resonantMass S b Q (gridRootIndex Q r) := by
  unfold gridAtomMass gridProfile finiteModeProfile resonantMass
  apply integral_congr_ae
  filter_upwards with y
  rw [actual_microscopic_sum_eq,abs_neg,Real.rpow_ofNat,show (4:ℕ)=2*2 by decide]
  simp only [pow_mul,sq_abs]
theorem gridMassCorrection_p4_complement (S : Finset ℕ) (b : ℕ→ℝ) (Q : ℕ)
    (hQ : 0<Q) (hS : ∀m∈S,0<m) (r : ℝ) :
    gridMassCorrection S b Q 0 4 r+gridMassCorrection S b Q (Q-1) 4 r= -gridAtomMass S b Q 4 r := by
  rw [gridMassCorrection_quartic,gridMassCorrection_quartic,gridAtomMass_eq_resonantMass]
  obtain ⟨h₀,h₁⟩ := quarticLocalCorrection_signs S b Q (gridRootIndex Q r) hQ hS
  rw [h₀,h₁]
  ring
theorem gridNormalizedMassCorrection_p4_complement (S : Finset ℕ) (b : ℕ→ℝ) (Q : ℕ)
    (hQ : 0<Q) (hS : ∀m∈S,0<m) (hC : 0<gridTotalAtomMass S b Q 4) (r : ℝ) :
    gridNormalizedMassCorrection S b Q (Q-1) 4 r= -gridNormalizedMassCorrection S b Q 0 4 r := by
  have h := gridMassCorrection_p4_complement S b Q hQ hS r
  have hsum : (∑ t∈rationalGrid Q,gridMassCorrection S b Q 0 4 t)+
      (∑ t∈rationalGrid Q,gridMassCorrection S b Q (Q-1) 4 t)= -gridTotalAtomMass S b Q 4 := by
    rw [←Finset.sum_add_distrib]
    simp_rw [gridMassCorrection_p4_complement S b Q hQ hS]
    rw [Finset.sum_neg_distrib]
    rfl
  unfold gridNormalizedMassCorrection
  let C := gridTotalAtomMass S b Q 4
  have hC' : C≠0 := hC.ne'
  change _ / C= -(_ / C)
  field_simp
  nlinarith [congrArg (fun x : ℝ=>x*gridTotalAtomMass S b Q 4) h,
    congrArg (fun x : ℝ=>x*gridAtomMass S b Q 4 r) hsum]

theorem finiteNormalizedQuarticLP_complement (sum : Bool) (S : Finset ℕ) (b : ℕ→ℝ) (Q : ℕ)
    (hQ : 0<Q) (hS : ∀m∈S,0<m) (hC : 0<gridTotalAtomMass S b Q 4) :
    LPOptimal sum (rationalGrid Q) (gridNormalizedMassCorrection S b Q 0 4)
      (∑ r∈rationalGrid Q,gridNormalizedFirstMoment S b Q 4 r) =
    LPOptimal sum (rationalGrid Q) (gridNormalizedMassCorrection S b Q (Q-1) 4)
      (∑ r∈rationalGrid Q,gridNormalizedFirstMoment S b Q 4 r) := by
  apply LPOptimal_eq_of_c_neg
  intro r _
  exact gridNormalizedMassCorrection_p4_complement S b Q hQ hS hC r

#print axioms finiteNormalizedQuarticLP_complement
end SineResonance
