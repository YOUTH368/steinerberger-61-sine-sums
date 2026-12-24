/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticFinalGapTransfer
import NormalizedQuarticFiniteGridCaps
import QuarticFiniteDenominatorCounting
import NormalizedQuarticTruncatedProfile
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace SineResonance
open SineSquareTail SineMovingRing Stein61 Stein61Rate SingleModeSuperquadratic NormalizedQuarticGap QuarticProfiniteTransfer

def canonicalQuarticTailGrid (N : ℕ) : Finset ℝ :=
  (rationalGrid (modulus N)).filter (fun r => 7 ≤ gridDenom (modulus N) r)

theorem canonicalQuarticGrid_special (N : ℕ) (hN : 3≤N) :
    proxySpecial⊆rationalGrid (modulus N) ∧ (0:ℝ)∈rationalGrid (modulus N) ∧
    gridDenom (modulus N) (1/2)=2 ∧ gridDenom (modulus N) (1/3)=3 ∧
    gridDenom (modulus N) (2/3)=3 ∧ gridDenom (modulus N) 0=1 := by
  have hQ := modulus_pos N
  have h2 : 2∣modulus N := (Nat.dvd_factorial (by decide : 0<2) (by omega : 2≤N)).trans (Nat.dvd_mul_left _ _)
  have h3 : 3∣modulus N := (Nat.dvd_factorial (by decide : 0<3) hN).trans (Nat.dvd_mul_left _ _)
  obtain ⟨hhalf,hhden,_⟩ := grid_half_mem_and_den _ hQ h2
  obtain ⟨hthird,htden,_⟩ := grid_third_mem_and_den _ hQ h3
  obtain ⟨htwo,hwden,_⟩ := grid_two_thirds_mem_and_den _ hQ h3
  obtain ⟨hzero,hzden,_⟩ := grid_zero_mem_and_den _ hQ
  refine ⟨?_,hzero,hhden,htden,hwden,hzden⟩
  intro r hr
  simp only [proxySpecial,Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl|rfl|rfl
  · exact hhalf
  · exact hthird
  · exact htwo

theorem canonicalQuarticTailGrid_subset_disjoint (N : ℕ) (hN:3≤N) :
    canonicalQuarticTailGrid N⊆rationalGrid (modulus N) ∧
    Disjoint (canonicalQuarticTailGrid N) proxySpecial := by
  refine ⟨Finset.filter_subset _ _,Finset.disjoint_left.mpr ?_⟩
  intro r hr hs
  have hh := (mem_filter.mp hr).2
  have hspec := canonicalQuarticGrid_special N hN
  simp only [proxySpecial,Finset.mem_insert,Finset.mem_singleton] at hs
  rcases hs with rfl|rfl|rfl
  · rw [hspec.2.2.1] at hh; omega
  · rw [hspec.2.2.2.1] at hh; omega
  · rw [hspec.2.2.2.2.1] at hh; omega

theorem canonicalQuarticGrid_mass_eq (N : ℕ) (r : ℝ) :
    gridAtomMass (sharpPositivePrefix N) sharpFourierWeight (modulus N) 4 r =
      truncatedM N (gridDenom (modulus N) r) :=
  (truncatedM_grid_eq N (modulus N) (modulus_pos N) r).symm

theorem canonicalQuarticGrid_firstMoment_nonneg (N : ℕ)
    (hM : 0 < gridTotalAtomMass (sharpPositivePrefix N) sharpFourierWeight (modulus N) 4) :
    0≤∑ r∈rationalGrid (modulus N),
      gridNormalizedFirstMoment (sharpPositivePrefix N) sharpFourierWeight (modulus N) 4 r := by
  apply sum_nonneg
  intro r _
  unfold gridNormalizedFirstMoment gridFirstMoment
  exact div_nonneg (integral_nonneg (fun y=>mul_nonneg (abs_nonneg y)
    (Real.rpow_nonneg (abs_nonneg _) _))) hM.le

theorem canonicalQuarticGrid_mass_lower (N : ℕ)
    (hM₁ : (3:ℝ)/8 < truncatedM N 1) :
    (3:ℝ)/8 < gridTotalAtomMass (sharpPositivePrefix N) sharpFourierWeight (modulus N) 4 := by
  have hzero := grid_zero_mem_and_den (modulus N) (modulus_pos N)
  have hmono : gridAtomMass (sharpPositivePrefix N) sharpFourierWeight (modulus N) 4 0≤
      gridTotalAtomMass (sharpPositivePrefix N) sharpFourierWeight (modulus N) 4 := by
    unfold gridTotalAtomMass
    exact single_le_sum (f:=fun r=>gridAtomMass (sharpPositivePrefix N) sharpFourierWeight (modulus N) 4 r)
      (fun r _=>quarticGridAtomMass_nonneg _ _ _ _) hzero.1
  rw [canonicalQuarticGrid_mass_eq, hzero.2.1] at hmono
  exact hM₁.trans_le hmono

#print axioms canonicalQuarticGrid_special
#print axioms canonicalQuarticTailGrid_subset_disjoint
#print axioms canonicalQuarticGrid_mass_eq
#print axioms canonicalQuarticGrid_firstMoment_nonneg
#print axioms canonicalQuarticGrid_mass_lower
end SineResonance
