/- SPDX-License-Identifier: MIT -/
import QuarticTupleCommonGeometry
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset intervalIntegral
open scoped Interval
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global

/-- Exact periodic transport of the actual common selected cell to the
full real microscopic coordinate, for a tuple of four positive modes. -/
theorem quartetCommon_integral_transport (n : ℕ) (hn : 0<n) (a : Fin 4→ℕ) (ha : ∀i,0<a i)
    (r : ℝ) (hr : r∈quartetCommonRoots a) (ψ : ℝ→ℝ) (hper : Function.Periodic ψ 1) :
    (n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*(∏ i,quartetSelected n (a i) r x)) =
      ∫ y,ψ (r+y/(n:ℝ))*(∏ i,quartetLift n (a i) y) := by
  let F (x : ℝ) := ψ x*(∏ i,quartetSelected n (a i) r x)
  let H (y : ℝ) := ψ (r+y/(n:ℝ))*(∏ i,quartetLift n (a i) y)
  have hnR : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hF : Function.Periodic F 1 := by
    intro x
    unfold F
    rw [hper x]
    congr 1
    apply prod_congr rfl
    intro i hi
    exact quartetSelected_periodic n (a i) (ha i) r x
  have hshift : (∫ x in (0:ℝ)..1,F x)=∫ x in r-1/2..r+1/2,F x := by
    have h := hF.intervalIntegral_add_eq 0 (r-1/2)
    rw [zero_add,show r-1/2+1=r+1/2 by ring] at h
    exact h
  change (n:ℝ)*(∫ x in (0:ℝ)..1,F x)=∫ y,H y
  rw [hshift]
  have he : (∫ y in (-(n:ℝ)/2)..((n:ℝ)/2),F (r+y/(n:ℝ)))=
      (n:ℝ)*(∫ x in r-1/2..r+1/2,F x) := by
    calc
      _ = ∫ y in (-(n:ℝ)/2)..((n:ℝ)/2),(fun z=>F (r+z)) ((n:ℝ)⁻¹*y) := by
        apply intervalIntegral.integral_congr
        intro y hy
        change F (r+y/(n:ℝ))=F (r+(n:ℝ)⁻¹*y)
        congr 1
        ring
      _ = (n:ℝ)*(∫ z in (-(1:ℝ)/2)..(1/2),F (r+z)) := by
        rw [intervalIntegral.integral_comp_mul_left (fun z=>F (r+z)) (inv_ne_zero hnR.ne'),inv_inv,smul_eq_mul]
        congr 2 <;> field_simp [hnR.ne']
      _ = _ := by
        rw [intervalIntegral.integral_comp_add_left]
        congr 2; ring
  rw [←he,intervalIntegral.integral_of_le (by linarith : -(n:ℝ)/2≤(n:ℝ)/2)]
  have hAll : ∀ᵐ y : ℝ ∂volume, ∀i : Fin 4, |y|≤(n:ℝ)/2 →
      quartetSelected n (a i) r (r+y/(n:ℝ))=quartetLift n (a i) y :=
    ae_all_iff.2 (fun i=>quartetSelected_local_ae n (a i) hn (ha i) r ((quartetCommonRoots_mem a r).1 hr i))
  have hlocal : (∫ y in Ioc (-(n:ℝ)/2) ((n:ℝ)/2),F (r+y/(n:ℝ)))=
      ∫ y in Ioc (-(n:ℝ)/2) ((n:ℝ)/2),H y := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_mono Measure.restrict_le_self hAll] with y hy hy'
    have hB : |y|≤(n:ℝ)/2 := abs_le.mpr ⟨by linarith [hy.1],hy.2⟩
    unfold F H
    simp_rw [fun i=>hy' i hB]
  rw [hlocal,←integral_Icc_eq_integral_Ioc,←MeasureTheory.integral_indicator measurableSet_Icc]
  apply MeasureTheory.integral_congr_ae
  apply Eventually.of_forall
  intro y
  by_cases hy : y∈Icc (-(n:ℝ)/2) ((n:ℝ)/2)
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy]
    have hfar : (n:ℝ)/2 < |y| := by
      apply lt_of_not_ge
      intro hh
      exact hy ⟨by linarith [(abs_le.mp hh).1],(abs_le.mp hh).2⟩
    unfold H
    rw [prod_eq_zero (mem_univ (0:Fin 4)) (quartetLift_zero_exterior n (a 0) (ha 0) y hfar),mul_zero]

#print axioms quartetCommon_integral_transport
end SineSquareTail
