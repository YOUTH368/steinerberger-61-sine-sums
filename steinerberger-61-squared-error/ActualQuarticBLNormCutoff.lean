/- SPDX-License-Identifier: MIT -/
import ActualQuarticUnconditionalCutoff
import FiniteModeCellPerturbation
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter Finset
open scoped Topology BigOperators
namespace SineSquareTail
open SingleModeSuperquadratic Stein61 Stein61Rate Stein61Fourier
theorem quarticPrefixBL_bounded (sum : Bool) (n M : ℕ) (hn : 2≤n) :
    BddAbove (BLSequenceValues sum (fun k=>quarticPrefixScaledDiff k M) n) := by
  refine ⟨∑ m∈quartetBox M,quarticActualCoeff m*quarticActualMajorant m,?_⟩
  intro z hz
  obtain ⟨G,L,ψ,hA,rfl⟩ := hz
  obtain ⟨hb,hc,hper,hG,hL⟩ := hA
  have hG' : ∀x,|ψ x|≤1 := fun x=>(hG x).trans hb.2.2.1
  have hL' : ∀x y,|ψ x-ψ y|≤|x-y| := fun x y=>(hL x y).trans (mul_le_of_le_one_left (abs_nonneg _) hb.2.2.2.1)
  have hB : ∀k≥2,∀m,|quartetScaledDiff k m ψ|≤quarticActualMajorant m :=
    fun k hk m=>quartetActualScaledDiff_bound k hk m ψ hc hper hG' hL'
  change |quarticPrefixScaledDiff n M ψ|≤_
  rw [quarticPrefixScaledDiff_eq_sum n M hn ψ hc hper hG' _ hB]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro m _hm
  rw [abs_mul,abs_of_nonneg (quarticActualCoeff_nonneg m)]
  exact mul_le_mul_of_nonneg_left (hB n hn m) (quarticActualCoeff_nonneg m)

/-- Sharp scale cutoff survives the full supremum for either bounded-Lipschitz budget. -/
theorem actualQuartic_BLNorm_cutoff (sum : Bool) (n M : ℕ) (hn : 2≤n) :
    |BLSequenceNorm sum quarticActualScaledDiff n -
      BLSequenceNorm sum (fun k=>quarticPrefixScaledDiff k M) n|≤
      quarticMajorantTail quarticActualMajorant M := by
  apply BLSequenceNorm_perturbation
  · exact quarticPrefixBL_bounded sum n M hn
  · intro G L ψ hA
    obtain ⟨hb,hc,hper,hG,hL⟩ := hA
    apply actualQuartic_full_scaled_cutoff n M hn ψ hc hper
    · exact fun x=>(hG x).trans hb.2.2.1
    · exact fun x y=>(hL x y).trans (mul_le_of_le_one_left (abs_nonneg _) hb.2.2.2.1)

theorem actualQuartic_BLNorm_uniform_cutoff (ε : ℝ) (hε : 0<ε) :
    ∃ M₀ : ℕ,∀ M≥M₀,∀ n≥2,∀ sum : Bool,
      |BLSequenceNorm sum quarticActualScaledDiff n -
      BLSequenceNorm sum (fun k=>quarticPrefixScaledDiff k M) n|<ε := by
  obtain ⟨M₀,hM⟩ := eventually_atTop.1 ((tendsto_order.1 actualQuartic_full_scaled_cutoff_tail_tendsto).2 ε hε)
  exact ⟨M₀,fun M hm n hn sum=>(actualQuartic_BLNorm_cutoff sum n M hn).trans_lt (hM M hm)⟩

#print axioms actualQuartic_BLNorm_cutoff
#print axioms actualQuartic_BLNorm_uniform_cutoff
end SineSquareTail
