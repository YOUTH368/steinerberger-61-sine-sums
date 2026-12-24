/- SPDX-License-Identifier: MIT -/
import ActualQuarticGridMaxGap
set_option warningAsError true
noncomputable section
open Set Finset
namespace SingleModeSuperquadratic
open Stein61

theorem LPOptimal_sum_negative_lower (s : Finset ℝ) (c : ℝ→ℝ) (I : ℝ)
    (hc : ∀r∈s,c r≤0) :
    (∑ r∈s,|c r|)≤LPOptimal true s c I := by
  unfold LPOptimal
  apply le_csSup (LPValues_bdd true s c I)
  refine ⟨1,0,fun _=>-1,⟨?_,?_,?_⟩,?_⟩
  · norm_num [BLBudget]
  · intro r hr; norm_num
  · intro r hr t ht; norm_num
  · unfold rootObjective
    simp only [zero_mul,add_zero]
    apply sum_congr rfl
    intro r hr
    rw [abs_of_nonpos (hc r hr)]
    ring

theorem LPOptimal_sum_upper (s : Finset ℝ) (c : ℝ→ℝ) (I : ℝ) (hI : 0≤I) :
    LPOptimal true s c I≤max (∑ r∈s,|c r|) I := by
  unfold LPOptimal
  apply csSup_le (LPValues_nonempty _ _ _ _)
  rintro x ⟨G,L,v,⟨⟨hG,hL,hG1,hL1,hGL⟩,hv,_⟩,rfl⟩
  let A := ∑ r∈s,|c r|
  let B := max A I
  have hA : 0≤A := sum_nonneg fun _ _=>abs_nonneg _
  have hB : 0≤B := hI.trans (le_max_right _ _)
  have hh : ∑ r∈s,c r*v r≤G*A := by
    unfold A
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro r hr
    refine (le_abs_self _).trans ?_
    rw [abs_mul,mul_comm G]
    exact mul_le_mul_of_nonneg_left (hv r hr) (abs_nonneg _)
  unfold rootObjective
  calc
    _≤G*A+L*I := add_le_add hh le_rfl
    _≤G*B+L*B := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hG)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hL)
    _=(G+L)*B := by ring
    _≤B := mul_le_of_le_one_left hB (hGL rfl)

/-- Sum-budget LP gap once the transport moment is below the all-negative
residue mass magnitude. The remaining analytic input is explicitly hI_gap. -/
theorem LPOptimal_sum_gap_of_moment (s : Finset ℝ) (c₀ c₁ : ℝ→ℝ) (I δ : ℝ)
    (hI : 0≤I) (hc₀ : ∀r∈s,c₀ r≤0)
    (hgap : δ≤(∑ r∈s,|c₀ r|)-(∑ r∈s,|c₁ r|))
    (hI_gap : δ≤(∑ r∈s,|c₀ r|)-I) :
    δ≤LPOptimal true s c₀ I-LPOptimal true s c₁ I := by
  have hlo := LPOptimal_sum_negative_lower s c₀ I hc₀
  have hhi := LPOptimal_sum_upper s c₁ I hI
  have h := max_le (show (∑ r∈s,|c₁ r|)≤(∑ r∈s,|c₀ r|)-δ by linarith)
    (show I≤(∑ r∈s,|c₀ r|)-δ by linarith)
  linarith [hhi.trans h]

#print axioms LPOptimal_sum_upper
#print axioms LPOptimal_sum_gap_of_moment
end SingleModeSuperquadratic
