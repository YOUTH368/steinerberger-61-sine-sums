/- SPDX-License-Identifier: MIT -/
import ActualFiniteModeNormalizedBL
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter Finset
open scoped Topology BigOperators
namespace SineResonance
open SineSquareTail Stein61Rate Stein61 Stein61Fourier SingleModeSuperquadratic

/-- A largest nonzero supported frequency has a rational resonance at
which all other nonzero modes are nonresonant. The grid atom mass there
is strictly positive, so any nontrivial finite signed coefficient family
has a positive total normalization mass. -/
theorem gridTotalAtomMass_pos_of_nontrivial (S : Finset ℕ) (b : ℕ→ℝ) (Q : ℕ) (hQ : 0<Q)
    (hm : ∀ m∈S,0<m) (hdiv : ∀ m∈S,m∣Q) (p : ℝ) (hp : 2<p)
    (hne : ∃ m∈S,b m≠0) :
    0<gridTotalAtomMass S b Q p := by
  classical
  let U := S.filter (fun m=>b m≠0)
  have hU : U.Nonempty := by
    obtain ⟨m,hm,hb⟩ := hne
    exact ⟨m,Finset.mem_filter.mpr ⟨hm,hb⟩⟩
  let M := U.max' hU
  have hMmem : M∈U := Finset.max'_mem U hU
  have hMS := (Finset.mem_filter.mp hMmem).1
  have hMb := (Finset.mem_filter.mp hMmem).2
  have hM : 0<M := hm M hMS
  obtain ⟨d,hd⟩ := hdiv M hMS
  have hd0 : 0<d := by
    by_contra! h
    have he : d=0 := by omega
    rw [he,Nat.mul_zero] at hd
    omega
  let h := if M=1 then 0 else d
  have hh : h<Q := by
    unfold h
    split_ifs with h1
    · exact hQ
    · rw [hd]
      have hM2 : 1<M := by omega
      exact lt_mul_of_one_lt_left hd0 hM2
  have hRes : (M*h)%Q=0 := by
    unfold h
    split_ifs
    · simp
    · rw [←hd,Nat.mod_self]
  have hProfile (y : ℝ) :
      finiteModeProfile S b Q h y=b M*cosTailErrorProfile ((M:ℝ)*y) := by
    unfold finiteModeProfile
    rw [Finset.sum_eq_single M]
    · unfold modeMicroscopicProfile
      rw [if_pos hRes]
    · intro m hm' hneM
      by_cases hb : b m=0
      · rw [hb,zero_mul]
      · have hUm : m∈U := Finset.mem_filter.mpr ⟨hm',hb⟩
        have hmM : m≤M := Finset.le_max' U m hUm
        have hmM' : m<M := lt_of_le_of_ne hmM hneM
        have hm0 := hm m hm'
        have hM2 : M≠1 := by omega
        have hh' : h=d := if_neg hM2
        have ht : m*d<Q := by rw [hd]; exact Nat.mul_lt_mul_of_pos_right hmM' hd0
        have hres : (m*h)%Q≠0 := by
          rw [hh',Nat.mod_eq_of_lt ht]
          exact (Nat.mul_pos hm0 hd0).ne'
        unfold modeMicroscopicProfile
        rw [if_neg hres,mul_zero]
    · intro hm'
      exact False.elim (hm' hMS)
  let r := rationalCenter Q h
  have hr : r∈rationalGrid Q := (rationalGrid_mem Q r).2 ⟨h,hh,rfl⟩
  have hMass : gridAtomMass S b Q p r>0 := by
    unfold gridAtomMass gridProfile r
    rw [gridRootIndex_center Q h hQ]
    simp_rw [hProfile,abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    rw [integral_const_mul]
    have hScale : (∫ y,|cosTailErrorProfile ((M:ℝ)*y)|^p)=
      ((M:ℝ)⁻¹)*(∫ y,|cosTailErrorProfile y|^p) := by
      have h := Measure.integral_comp_mul_left (fun y : ℝ=>|cosTailErrorProfile y|^p) (M:ℝ)
      rw [abs_of_pos (inv_pos.mpr (show 0<(M:ℝ) by exact_mod_cast hM)),smul_eq_mul] at h
      exact h
    rw [hScale]
    change 0< |b M|^p*((M:ℝ)⁻¹*oneModeProfileMass p)
    exact mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hMb) _) (mul_pos (inv_pos.mpr (by exact_mod_cast hM)) (oneModeProfileMass_pos p hp))
  unfold gridTotalAtomMass
  exact hMass.trans_le (Finset.single_le_sum (f:=gridAtomMass S b Q p)
    (fun t _=>integral_nonneg fun _=>Real.rpow_nonneg (abs_nonneg _) _) hr)

theorem actual_finite_grid_normalized_BL_limit_nontrivial (sum : Bool) (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ)
    (hQ : 0<Q) (hm : ∀ m∈S,0<m) (hdiv : ∀ m∈S,m∣Q) (p : ℝ) (hp : 2<p)
    (hne : ∃ m∈S,b m≠0) :
    Tendsto (BLSequenceNorm sum (gridNormalizedDiscrepancy S b Q j p)) atTop
      (𝓝 (LPOptimal sum (rationalGrid Q) (gridNormalizedMassCorrection S b Q j p)
        (∑ r∈rationalGrid Q,gridNormalizedFirstMoment S b Q p r))) :=
  actual_finite_grid_normalized_BL_limit sum S b Q j hQ hm hdiv p hp
    (gridTotalAtomMass_pos_of_nontrivial S b Q hQ hm hdiv p hp hne)

#print axioms gridTotalAtomMass_pos_of_nontrivial
#print axioms actual_finite_grid_normalized_BL_limit_nontrivial
end SineResonance
