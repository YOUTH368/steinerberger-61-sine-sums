/- SPDX-License-Identifier: MIT -/
import ActualQuarticInfiniteCutoff
import QuarticWeightedMajorant
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter Finset
open scoped Topology BigOperators Interval
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61AlmostEverywhere

theorem quarticActualCoeff_eq_quartetCoeff (m : QuartetIndex) :
    quarticActualCoeff m=quartetCoeff m := by
  unfold quarticActualCoeff quartetCoeff
  simp_rw [coeff_shift_weight,sharpFourierWeight_shift,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

def quarticActualMajorant (m : QuartetIndex) : ℝ :=
    quartetGlobalMajorant (quartetFrequencies m)

theorem quarticActualMajorant_summable :
    Summable (fun m=>quarticActualCoeff m*quarticActualMajorant m) := by
  simp_rw [quarticActualCoeff_eq_quartetCoeff]
  exact quartetWeightedMajorant_summable

theorem quartetActualScaledDiff_bound (n : ℕ) (hn : 2≤n) (m : QuartetIndex) (ψ : ℝ→ℝ)
    (hc : Continuous ψ) (hper : Function.Periodic ψ 1) (hb : ∀x,|ψ x|≤1)
    (hl : ∀x y,|ψ x-ψ y|≤|x-y|) :
    |quartetScaledDiff n m ψ|≤quarticActualMajorant m :=
  quartetGlobalError_bound n hn (quartetFrequencies m) (fun _i=>Nat.succ_pos _) ψ hc.measurable hper hb hl

/-- Exact full rational atom test identity with actual weighted fourth-order
profile tuples. For continuous periodic BL tests no assumptions beyond the
unit Lipschitz/sup budget remain. -/
theorem actualQuartic_full_atom_eq (ψ : ℝ→ℝ) (hc : Continuous ψ) (hper : Function.Periodic ψ 1)
    (hb : ∀ x, |ψ x|≤1) (hl : ∀x y,|ψ x-ψ y|≤|x-y|) :
    Summable (fun m=>quarticActualCoeff m*quartetAtomTest m ψ) ∧
    actualQuarticAtomTest ψ=∑' m : QuartetIndex,quarticActualCoeff m*quartetAtomTest m ψ :=
  quartetFull_atom_eq_of_bound ψ hc hper hb quarticActualMajorant quarticActualMajorant_summable
    (fun n hn m=>quartetActualScaledDiff_bound n hn m ψ hc hper hb hl)

/-- Exact actual full infinite scaled quartic error, absolutely summable. -/
theorem actualQuartic_full_scaled_eq (n : ℕ) (hn : 2≤n) (ψ : ℝ→ℝ) (hc : Continuous ψ)
    (hper : Function.Periodic ψ 1) (hb : ∀ x,|ψ x|≤1) (hl : ∀x y,|ψ x-ψ y|≤|x-y|) :
    Summable (fun m=>quarticActualCoeff m*quartetScaledDiff n m ψ) ∧
    quarticActualScaledDiff n ψ=∑' m : QuartetIndex,quarticActualCoeff m*quartetScaledDiff n m ψ :=
  ⟨quartetScaledDiff_summable n hn ψ quarticActualMajorant quarticActualMajorant_summable
      (fun m=>quartetActualScaledDiff_bound n hn m ψ hc hper hb hl),
    quarticActualScaledDiff_eq_tsum n hn ψ hc hper hb quarticActualMajorant quarticActualMajorant_summable
      (fun n hn m=>quartetActualScaledDiff_bound n hn m ψ hc hper hb hl)⟩

/-- Unconditional uniform-in-n, uniform-in-test sharp scaled cutoff for actual
full infinite sine-sum quartic discrepancy. The tail tends to zero with M;
this is a new precise infinite-mode transfer, not merely a fixed-n cutoff. -/
theorem actualQuartic_full_scaled_cutoff (n M : ℕ) (hn : 2≤n) (ψ : ℝ→ℝ) (hc : Continuous ψ)
    (hper : Function.Periodic ψ 1) (hb : ∀ x,|ψ x|≤1) (hl : ∀x y,|ψ x-ψ y|≤|x-y|) :
    |quarticActualScaledDiff n ψ-quarticPrefixScaledDiff n M ψ|≤quarticMajorantTail quarticActualMajorant M :=
  actualQuartic_scaled_cutoff_bound n M hn ψ hc hper hb quarticActualMajorant quarticActualMajorant_summable
    (fun n hn m=>quartetActualScaledDiff_bound n hn m ψ hc hper hb hl)

theorem actualQuartic_full_scaled_cutoff_tail_tendsto :
    Tendsto (quarticMajorantTail quarticActualMajorant) atTop (𝓝 0) :=
  quarticMajorantTail_tendsto quarticActualMajorant quarticActualMajorant_summable

/-- Uniform quantitative estimate stated directly in epsilon form. -/
theorem actualQuartic_full_uniform_cutoff (ε : ℝ) (hε : 0<ε) :
    ∃ M₀ : ℕ,∀ M≥M₀,∀ n≥2,∀ ψ : ℝ→ℝ, Continuous ψ→Function.Periodic ψ 1→
      (∀ x,|ψ x|≤1)→(∀ x y,|ψ x-ψ y|≤|x-y|)→
      |quarticActualScaledDiff n ψ-quarticPrefixScaledDiff n M ψ|<ε := by
  obtain ⟨M₀,hM⟩ := eventually_atTop.1 ((tendsto_order.1 actualQuartic_full_scaled_cutoff_tail_tendsto).2 ε hε)
  exact ⟨M₀,fun M hM' n hn ψ hc hper hb hl=>
    (actualQuartic_full_scaled_cutoff n M hn ψ hc hper hb hl).trans_lt (hM M hM')⟩

#print axioms actualQuartic_full_atom_eq
#print axioms actualQuartic_full_scaled_eq
#print axioms actualQuartic_full_scaled_cutoff
#print axioms actualQuartic_full_uniform_cutoff
end SineSquareTail
