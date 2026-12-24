/- SPDX-License-Identifier: MIT -/
import QuarticSumBudgetGap
import ActualQuarticFiniteOscillation
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace SineResonance
open SingleModeSuperquadratic

/-- Actual finite quartic sum-budget residue LP separation, conditional only
on a positive aggregate deficit between resonant mass and transport moment.
All correction signs and the half-root gap are already unconditional. -/
theorem actual_quartic_grid_sum_LP_gap_of_moment (S : Finset ℕ) (b : ℕ→ℝ) (d : ℕ) (hd : 0<d)
    (hS : ∀m∈S,0 < m) (hb : ∀m∈S,0 ≤ b m) (h₁ : 1∈S) (h₂ : 2∈S)
    (hb₁ : 0 < b 1) (hb₂ : 0 < b 2)
    (η : ℝ) (_hη : 0<η)
    (hmoment : η≤(∑ r∈rationalGrid (2*d),resonantMass S b (2*d) (gridRootIndex (2*d) r)/2)-
      ∑ r∈rationalGrid (2*d),gridFirstMoment S b (2*d) 4 r) :
    min η (2*min (2*b 2^4*(∫ y,positiveProfile 2 y^3*modeCos 2 y))
          (2*b 1*b 2^3*(∫ y,positiveProfile 2 y^3*modeCos 1 y))) ≤
      LPOptimal true (rationalGrid (2*d)) (gridMassCorrection S b (2*d) 0 4)
        (∑ r∈rationalGrid (2*d),gridFirstMoment S b (2*d) 4 r) -
      LPOptimal true (rationalGrid (2*d)) (gridMassCorrection S b (2*d) (2*d-1) 4)
        (∑ r∈rationalGrid (2*d),gridFirstMoment S b (2*d) 4 r) := by
  let s := rationalGrid (2*d)
  let I := ∑ r∈s,gridFirstMoment S b (2*d) 4 r
  let c₀ := gridMassCorrection S b (2*d) 0 4
  let c₁ := gridMassCorrection S b (2*d) (2*d-1) 4
  let g := min (2*b 2^4*(∫ y,positiveProfile 2 y^3*modeCos 2 y))
          (2*b 1*b 2^3*(∫ y,positiveProfile 2 y^3*modeCos 1 y))
  change min η (2*g)≤LPOptimal true s c₀ I-LPOptimal true s c₁ I
  have hQ : 0<2*d := by omega
  obtain ⟨hg,hgap⟩ := half_grid_gap S b d hd hS hb h₁ h₂ hb₁ hb₂
  have hI : 0≤I := sum_nonneg (fun r hr=>integral_nonneg (fun _=>by positivity))
  have hc (r : ℝ) : c₀ r≤0 := by
    unfold c₀
    rw [gridMassCorrection_quartic,(quarticLocalCorrection_signs S b (2*d) (gridRootIndex (2*d) r) hQ hS).1]
    linarith [resonantMass_nonneg S b (2*d) (gridRootIndex (2*d) r),
      nonresCorrection_nonneg S b (2*d) (gridRootIndex (2*d) r) hS hb]
  have hA (r : ℝ) : resonantMass S b (2*d) (gridRootIndex (2*d) r)/2≤|c₀ r| := by
    rw [abs_of_nonpos (hc r)]
    unfold c₀
    rw [gridMassCorrection_quartic,(quarticLocalCorrection_signs S b (2*d) (gridRootIndex (2*d) r) hQ hS).1]
    linarith [nonresCorrection_nonneg S b (2*d) (gridRootIndex (2*d) r) hS hb]
  apply LPOptimal_sum_gap_of_moment s c₀ c₁ I _ hI (fun r _=>hc r)
  · exact (min_le_right _ _).trans hgap
  · exact (min_le_left _ _).trans (hmoment.trans (sub_le_sub_right (sum_le_sum fun r _=>hA r) _))

#print axioms actual_quartic_grid_sum_LP_gap_of_moment
end SineResonance
