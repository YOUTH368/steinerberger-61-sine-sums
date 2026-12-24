/- SPDX-License-Identifier: MIT -/
import ActualQuarticUniformGap
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
namespace SineResonance

theorem resonantMass_nonneg (S : Finset ℕ) (b : ℕ→ℝ) (Q h : ℕ) :
    0≤resonantMass S b Q h := by
  unfold resonantMass
  exact integral_nonneg (fun _=>by positivity)

theorem nonresCorrection_nonneg (S : Finset ℕ) (b : ℕ→ℝ) (Q h : ℕ)
    (hS : ∀m∈S,0 < m) (hb : ∀m∈S,0 ≤ b m) :
    0≤nonresCorrection S b Q h := by
  let R := resonantModes S Q h
  have hR (i : ℕ) (hi : i∈R) : 0 < i := hS i (Finset.mem_filter.mp hi).1
  have hbR (i : ℕ) (hi : i∈R) : 0 ≤ b i := hb i (Finset.mem_filter.mp hi).1
  have hJ (i : ℕ) : 0 ≤ ∫ y,finiteResProfile R b y^3*modeCos i y := by
    unfold modeCos
    rw [finiteResProfile_fourier_cube_eq R b hR]
    exact sum_nonneg fun j hj=>sum_nonneg fun k hk=>sum_nonneg fun l hl=>
      mixedWeightedTerm_integral_nonneg b j k l (hR j hj) (hR k hk) (hR l hl)
        (hbR j hj) (hbR k hk) (hbR l hl) i
  unfold nonresCorrection
  exact mul_nonneg (by norm_num) (sum_nonneg fun i hi=>mul_nonneg (hb i (Finset.mem_filter.mp hi).1) (hJ i))

theorem abs_sub_gap (a b : ℝ) (_ha : 0≤a) (_hb : 0≤b) :
    a+b-|a-b|=2*min a b := by
  rcases le_total a b with hh|hh
  · rw [min_eq_left hh,abs_of_nonpos (sub_nonpos.mpr hh)]
    ring
  · rw [min_eq_right hh,abs_of_nonneg (sub_nonneg.mpr hh)]
    ring

/-- Aggregate raw correction L1 separation between profinite residues 0 and
−1 for any finite rational-root list containing the half-root. A fixed
strict lower bound does not depend on any other finite modes or roots. -/
theorem actual_quartic_aggregate_correction_gap (S : Finset ℕ) (b : ℕ→ℝ)
    (hS : ∀m∈S,0 < m) (hb : ∀m∈S,0 ≤ b m)
    (h₁ : 1∈S) (h₂ : 2∈S) (hb₁ : 0 < b 1) (hb₂ : 0 < b 2)
    (roots : Finset (ℕ×ℕ)) (hroots : ∀r∈roots,0 < r.1) (hhalf : (2,1)∈roots) :
    let g := min (2*b 2^4*(∫ y,positiveProfile 2 y^3*modeCos 2 y))
          (2*b 1*b 2^3*(∫ y,positiveProfile 2 y^3*modeCos 1 y))
    0<g ∧ 2*g≤(∑ r∈roots,|quarticLocalCorrection S b r.1 r.2 0|)-
      (∑ r∈roots,|quarticLocalCorrection S b r.1 r.2 (r.1-1)|) := by
  dsimp only
  obtain ⟨hg,hgap⟩ := half_root_uniform_quartic_gap S b hS hb h₁ h₂ hb₁ hb₂
  constructor
  · exact hg
  · rw [←Finset.sum_sub_distrib]
    have he (r : ℕ×ℕ) (hr : r∈roots) :
        |quarticLocalCorrection S b r.1 r.2 0|-|quarticLocalCorrection S b r.1 r.2 (r.1-1)| =
          2*min (resonantMass S b r.1 r.2/2) (nonresCorrection S b r.1 r.2) := by
      obtain ⟨hz,hl⟩ := quarticLocalCorrection_signs S b r.1 r.2 (hroots r hr) hS
      rw [hz,hl]
      have hA := resonantMass_nonneg S b r.1 r.2
      have hB := nonresCorrection_nonneg S b r.1 r.2 hS hb
      rw [abs_of_nonpos (by linarith : -resonantMass S b r.1 r.2/2-nonresCorrection S b r.1 r.2≤0)]
      rw [show -resonantMass S b r.1 r.2/2+nonresCorrection S b r.1 r.2= -(resonantMass S b r.1 r.2/2-nonresCorrection S b r.1 r.2) by ring,abs_neg]
      rw [show -(-resonantMass S b r.1 r.2/2-nonresCorrection S b r.1 r.2)=resonantMass S b r.1 r.2/2+nonresCorrection S b r.1 r.2 by ring]
      exact abs_sub_gap _ _ (by linarith) hB
    have hsingle : 2*min (resonantMass S b 2 1/2) (nonresCorrection S b 2 1)≤
        ∑ r∈roots,(|quarticLocalCorrection S b r.1 r.2 0|-|quarticLocalCorrection S b r.1 r.2 (r.1-1)|) := by
      rw [←he (2,1) hhalf]
      apply single_le_sum (f:=fun r=>|quarticLocalCorrection S b r.1 r.2 0|-|quarticLocalCorrection S b r.1 r.2 (r.1-1)|) _ hhalf
      intro r hr
      rw [he r hr]
      exact mul_nonneg (by norm_num) (le_min (by linarith [resonantMass_nonneg S b r.1 r.2]) (nonresCorrection_nonneg S b r.1 r.2 hS hb))
    exact (mul_le_mul_of_nonneg_left hgap (by norm_num)).trans hsingle

#print axioms actual_quartic_aggregate_correction_gap
end SineResonance
