/- SPDX-License-Identifier: MIT -/
import QuarticAggregateGap
import ActualFiniteModeGlobalBL
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace SineResonance
open SingleModeSuperquadratic Stein61

theorem gridMassCorrection_quartic (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ) (r : ℝ) :
    gridMassCorrection S b Q j 4 r = quarticLocalCorrection S b Q (gridRootIndex Q r) j := by
  unfold gridMassCorrection quarticLocalCorrection gridProfile gridCorrection finiteModeProfile finiteModeCorrection
  apply integral_congr_ae
  filter_upwards with y
  rw [show (4:ℝ)-2=(2:ℕ) by norm_num,Real.rpow_natCast,sq_abs]
  ring

theorem half_resonantModes_eq (S : Finset ℕ) (d : ℕ) (hd : 0<d) :
    resonantModes S (2*d) d=resonantModes S 2 1 := by
  unfold resonantModes
  ext m
  simp only [mem_filter,mul_one,Nat.mul_mod_mul_right,Nat.mul_eq_zero,hd.ne',or_false]

theorem half_nonresonantModes_eq (S : Finset ℕ) (d : ℕ) (hd : 0<d) :
    nonresonantModes S (2*d) d=nonresonantModes S 2 1 := by
  unfold nonresonantModes
  ext m
  simp [Nat.mul_mod_mul_right,hd.ne']

theorem half_grid_gap (S : Finset ℕ) (b : ℕ→ℝ) (d : ℕ) (hd : 0<d)
    (hS : ∀m∈S,0 < m) (hb : ∀m∈S,0 ≤ b m) (h₁ : 1∈S) (h₂ : 2∈S)
    (hb₁ : 0 < b 1) (hb₂ : 0 < b 2) :
    let g := min (2*b 2^4*(∫ y,positiveProfile 2 y^3*modeCos 2 y))
          (2*b 1*b 2^3*(∫ y,positiveProfile 2 y^3*modeCos 1 y))
    0 < g ∧ 2*g≤
      (∑ r∈rationalGrid (2*d),|gridMassCorrection S b (2*d) 0 4 r|)-
        ∑ r∈rationalGrid (2*d),|gridMassCorrection S b (2*d) (2*d-1) 4 r| := by
  dsimp only
  have hQ : 0<2*d := by omega
  obtain ⟨hg,hgap⟩ := half_root_uniform_quartic_gap S b hS hb h₁ h₂ hb₁ hb₂
  let r₀ := rationalCenter (2*d) d
  have hr₀ : r₀∈rationalGrid (2*d) := (rationalGrid_mem _ _).2 ⟨d,by omega,rfl⟩
  have heq : gridRootIndex (2*d) r₀=d := gridRootIndex_center _ _ hQ
  have hR : resonantMass S b (2*d) d=resonantMass S b 2 1 := by
    unfold resonantMass
    rw [half_resonantModes_eq S d hd]
  have hN : nonresCorrection S b (2*d) d=nonresCorrection S b 2 1 := by
    unfold nonresCorrection
    rw [half_resonantModes_eq S d hd,half_nonresonantModes_eq S d hd]
  have he (r : ℝ) :
      |gridMassCorrection S b (2*d) 0 4 r|-|gridMassCorrection S b (2*d) (2*d-1) 4 r| =
        2*min (resonantMass S b (2*d) (gridRootIndex (2*d) r)/2)
          (nonresCorrection S b (2*d) (gridRootIndex (2*d) r)) := by
    rw [gridMassCorrection_quartic,gridMassCorrection_quartic]
    obtain ⟨hz,hl⟩ := quarticLocalCorrection_signs S b (2*d) (gridRootIndex (2*d) r) hQ hS
    rw [hz,hl]
    have hA := resonantMass_nonneg S b (2*d) (gridRootIndex (2*d) r)
    have hB := nonresCorrection_nonneg S b (2*d) (gridRootIndex (2*d) r) hS hb
    rw [abs_of_nonpos (by linarith : -resonantMass S b (2*d) (gridRootIndex (2*d) r)/2-nonresCorrection S b (2*d) (gridRootIndex (2*d) r)≤0)]
    rw [show -resonantMass S b (2*d) (gridRootIndex (2*d) r)/2+nonresCorrection S b (2*d) (gridRootIndex (2*d) r)=
      -(resonantMass S b (2*d) (gridRootIndex (2*d) r)/2-nonresCorrection S b (2*d) (gridRootIndex (2*d) r)) by ring,abs_neg]
    rw [show -(-resonantMass S b (2*d) (gridRootIndex (2*d) r)/2-nonresCorrection S b (2*d) (gridRootIndex (2*d) r))=
      resonantMass S b (2*d) (gridRootIndex (2*d) r)/2+nonresCorrection S b (2*d) (gridRootIndex (2*d) r) by ring]
    exact abs_sub_gap _ _ (by linarith) hB
  refine ⟨hg,?_⟩
  rw [←Finset.sum_sub_distrib]
  have hl : 2*min (resonantMass S b 2 1/2) (nonresCorrection S b 2 1)≤
      ∑ r∈rationalGrid (2*d),(|gridMassCorrection S b (2*d) 0 4 r|-|gridMassCorrection S b (2*d) (2*d-1) 4 r|) := by
    have h := he r₀
    rw [heq,hR,hN] at h
    rw [←h]
    apply single_le_sum (f:=fun r=>|gridMassCorrection S b (2*d) 0 4 r|-|gridMassCorrection S b (2*d) (2*d-1) 4 r|) _ hr₀
    intro r hr
    rw [he r]
    exact mul_nonneg (by norm_num) (le_min (by linarith [resonantMass_nonneg S b (2*d) (gridRootIndex (2*d) r)])
      (nonresCorrection_nonneg S b (2*d) (gridRootIndex (2*d) r) hS hb))
  exact (mul_le_mul_of_nonneg_left hgap (by norm_num)).trans hl

theorem LPOptimal_max_negative (s : Finset ℝ) (c : ℝ→ℝ) (I : ℝ)
    (hc : ∀r∈s,c r≤0) :
    (∑ r∈s,|c r|)+I≤LPOptimal false s c I := by
  unfold LPOptimal
  apply le_csSup (LPValues_bdd false s c I)
  refine ⟨1,1,fun _=>-1,⟨?_,?_,?_⟩,?_⟩
  · norm_num [BLBudget]
  · intro r hr; norm_num
  · intro r hr t ht
    simpa using (circleGap_bounds (r-t)).1
  · unfold rootObjective
    rw [one_mul]
    congr 1
    apply sum_congr rfl
    intro r hr
    rw [abs_of_nonpos (hc r hr)]
    ring

/-- Strict separation of the exact limiting raw maximum-budget BL coefficients
of every finite positive set containing frequencies 1,2. -/
theorem actual_quartic_grid_max_LP_gap (S : Finset ℕ) (b : ℕ→ℝ) (d : ℕ) (hd : 0<d)
    (hS : ∀m∈S,0 < m) (hb : ∀m∈S,0 ≤ b m) (h₁ : 1∈S) (h₂ : 2∈S)
    (hb₁ : 0 < b 1) (hb₂ : 0 < b 2) :
    LPOptimal false (rationalGrid (2*d)) (gridMassCorrection S b (2*d) (2*d-1) 4)
      (∑ r∈rationalGrid (2*d),gridFirstMoment S b (2*d) 4 r) <
      LPOptimal false (rationalGrid (2*d)) (gridMassCorrection S b (2*d) 0 4)
        (∑ r∈rationalGrid (2*d),gridFirstMoment S b (2*d) 4 r) := by
  let s := rationalGrid (2*d)
  let I := ∑ r∈s,gridFirstMoment S b (2*d) 4 r
  let c₀ := gridMassCorrection S b (2*d) 0 4
  let c₁ := gridMassCorrection S b (2*d) (2*d-1) 4
  change LPOptimal false s c₁ I < LPOptimal false s c₀ I
  obtain ⟨hg,hgap⟩ := half_grid_gap S b d hd hS hb h₁ h₂ hb₁ hb₂
  have hI : 0≤I := sum_nonneg (fun r hr=>integral_nonneg (fun _=>by positivity))
  have hc (r : ℝ) (hr : r∈s) : c₀ r≤0 := by
    unfold c₀
    rw [gridMassCorrection_quartic,(quarticLocalCorrection_signs S b (2*d) (gridRootIndex (2*d) r) (by omega) hS).1]
    linarith [resonantMass_nonneg S b (2*d) (gridRootIndex (2*d) r),
      nonresCorrection_nonneg S b (2*d) (gridRootIndex (2*d) r) hS hb]
  have hlo := LPOptimal_max_negative s c₀ I hc
  have hhi : LPOptimal false s c₁ I≤(∑ r∈s,|c₁ r|)+I := by
    unfold LPOptimal
    apply csSup_le (LPValues_nonempty _ _ _ _)
    intro x hx
    -- explicit upper bound independent of selected bounding witness
    obtain ⟨G,L,v,⟨⟨hG,hL,hG1,hL1,_⟩,hv,_⟩,rfl⟩ := hx
    unfold rootObjective
    exact add_le_add (sum_le_sum fun r hr=> (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) ((hv r hr).trans hG1)))
      (mul_le_of_le_one_left hI hL1)
  change 2*min _ _≤(∑ r∈s,|c₀ r|)-(∑ r∈s,|c₁ r|) at hgap
  linarith

#print axioms half_grid_gap
#print axioms actual_quartic_grid_max_LP_gap
end SineResonance
