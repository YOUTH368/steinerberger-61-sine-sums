/- SPDX-License-Identifier: MIT -/
import SharpSignedDiagonalPieces
import SharpBLNormBase
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set intervalIntegral Finset
namespace SineSharpLower
open Stein61 Stein61Rate Stein61Fourier SineSquareTail SineSharpPair

/-- BL functional difference for a signed weighted cosine-tail series.
The limiting functional is a signed-grid expansion; no positivity
assumption on b is imposed. -/
def signedBLTestError (b : ℕ→ℝ) (n : ℕ) (ψ : ℝ→ℝ) : ℝ :=
  (n:ℝ)*(∫ x in (0:ℝ)..1,(signedTailError b n x)^2*ψ x)-squareGridEval b ψ

def signedBLValues (b : ℕ→ℝ) (n : ℕ) : Set ℝ :=
  {r | ∃ ψ : ℝ→ℝ, BLAdmissible ψ ∧ r=|signedBLTestError b n ψ|}

def signedBLNorm (b : ℕ→ℝ) (n : ℕ) : ℝ := sSup (signedBLValues b n)

theorem signedBLValues_nonempty (b : ℕ→ℝ) (n : ℕ) : (signedBLValues b n).Nonempty :=
  ⟨_,fun _=>0,blAdmissible_zero,rfl⟩

theorem signedBLNorm_upper_of_uniform (b : ℕ→ℝ) (n : ℕ) (hn : 2≤n) (U : ℝ)
    (hU : ∀ ψ : ℝ→ℝ, BLAdmissible ψ → |signedCenteredScaledTestError b n ψ|≤U) :
    BddAbove (signedBLValues b n) ∧ blScale n*signedBLNorm b n≤U := by
  have hs := blScale_pos n hn
  have hle : ∀ r∈signedBLValues b n, r≤U/blScale n := by
    intro r hr
    obtain ⟨ψ,hψ,rfl⟩ := hr
    have hh := hU ψ hψ
    change |blScale n*signedBLTestError b n ψ|≤U at hh
    rw [abs_mul,abs_of_pos hs] at hh
    exact (le_div_iff₀ hs).2 (by simpa only [mul_comm] using hh)
  refine ⟨⟨_,hle⟩,?_⟩
  have hsup := csSup_le (signedBLValues_nonempty b n) hle
  unfold signedBLNorm
  exact (mul_le_mul_of_nonneg_left hsup hs.le).trans_eq (by field_simp)

theorem signed_scaled_test_le_norm (b : ℕ→ℝ) (n : ℕ) (hn : 2≤n)
    (ψ : ℝ→ℝ) (hψ : BLAdmissible ψ) (hBdd : BddAbove (signedBLValues b n)) :
    signedCenteredScaledTestError b n ψ≤blScale n*signedBLNorm b n := by
  change blScale n*signedBLTestError b n ψ≤_
  apply mul_le_mul_of_nonneg_left _ (blScale_pos n hn).le
  refine (le_abs_self _).trans ?_
  exact le_csSup hBdd ⟨ψ,hψ,rfl⟩

def signedDiagonalUniformBound (b : ℕ→ℝ) (n : ℕ) : ℝ :=
  (4/Real.log (n:ℝ))*(∑' i,b i^2)+diagonalMomentScale n*(∑' i,signedDiagonalCoeff b i)

theorem signedDiagonalUniformBound_tendsto (b : ℕ→ℝ) :
    Tendsto (signedDiagonalUniformBound b) atTop (𝓝 (signedBLConstant b)) := by
  have hlog : Tendsto (fun n : ℕ=>Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hzero := (tendsto_const_nhds (x:=(4:ℝ))).div_atTop hlog
  have h1 := hzero.mul_const (∑' i,b i^2)
  have h2 := diagonal_circle_limit.mul_const (∑' i,signedDiagonalCoeff b i)
  have he : (1/(4*Real.pi^2))*(∑' i,signedDiagonalCoeff b i)=signedBLConstant b := by
    unfold signedBLConstant; ring
  rw [← he]
  convert h1.add h2 using 1
  · rfl
  · simp

def SignedOffdiagEnvelope (b : ℕ→ℝ) (B : ℕ→ℝ) : Prop :=
  Tendsto B atTop (𝓝 0) ∧ ∀ n : ℕ, 2≤n → ∀ ψ : ℝ→ℝ, BLAdmissible ψ →
    |∑' z,signedScaledOffdiagPair b n ψ z|≤B n

theorem signedOffdiagEnvelope_exists (b : ℕ→ℝ) (hSb : Summable (fun i=>|b i|))
    (hLb : Summable (fun i=>|b i| *Real.log ((i:ℝ)+1))) :
    ∃ B : ℕ→ℝ, SignedOffdiagEnvelope b B := by
  obtain ⟨B,hB,h⟩ := signed_offdiag_uniform_vanishing b hSb hLb 1 zero_le_one 1
  refine ⟨B,hB,?_⟩
  intro n hn ψ hψ
  obtain ⟨hp,hL,hb⟩ := blAdmissible_unit ψ hψ
  exact h n hn ψ hL hp hb

theorem signedBL_norm_scaled_upper (b : ℕ→ℝ) (hSb : Summable (fun i=>|b i|))
    (B : ℕ→ℝ) (hB : SignedOffdiagEnvelope b B) (n : ℕ) (hn : 2≤n) :
    BddAbove (signedBLValues b n) ∧ blScale n*signedBLNorm b n≤signedDiagonalUniformBound b n+B n := by
  apply signedBLNorm_upper_of_uniform b n hn
  intro ψ hψ
  obtain ⟨hp,hL,hb⟩ := blAdmissible_unit ψ hψ
  have hLip (x y : ℝ) : |ψ x-ψ y|≤(1:ℝ)*|x-y| := by
    simpa only [Real.dist_eq,NNReal.coe_one] using hL.dist_le_mul x y
  rw [signed_centered_scaled_test_split b hSb n ψ hL.continuous.measurable 1 zero_le_one hb]
  refine (abs_add_le _ _).trans (add_le_add ?_ (hB.2 n hn ψ hψ))
  simpa only [one_mul,mul_one,signedDiagonalUniformBound] using
    (signed_scaled_diagonal_sum_bound b hSb n hn ψ hL.continuous.measurable hp 1 1 zero_le_one zero_le_one hb hLip).2

def signedGridLowerEnvelope (b : ℕ→ℝ) (B : ℕ→ℝ) (M n : ℕ) : ℝ :=
  signedGridPrefixValue b M n-signedDiagonalTailBound b M n-B n

theorem signed_grid_lower (b : ℕ→ℝ) (hSb : Summable (fun i=>|b i|))
    (B : ℕ→ℝ) (hB : SignedOffdiagEnvelope b B) (M n : ℕ) (hn : 2≤n) :
    signedGridLowerEnvelope b B M n≤blScale n*signedBLNorm b n := by
  let ψ := normalizedGridTest M
  have hadm : BLAdmissible ψ := normalizedGridTest_admissible M
  obtain ⟨hp,hL,hb⟩ := blAdmissible_unit ψ hadm
  have hLip (x y : ℝ) : |ψ x-ψ y|≤|x-y| := by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hL.dist_le_mul x y
  have htail := signed_scaled_diagonal_tail_bound b hSb M n hn ψ hL.continuous.measurable hp hb hLip
  have hoff := hB.2 n hn ψ hadm
  refine (show signedGridLowerEnvelope b B M n≤signedCenteredScaledTestError b n ψ from ?_).trans
    (signed_scaled_test_le_norm b n hn ψ hadm (signedBL_norm_scaled_upper b hSb B hB n hn).1)
  rw [signed_centered_scaled_test_split b hSb n ψ hL.continuous.measurable 1 zero_le_one hb]
  unfold signedGridLowerEnvelope signedGridPrefixValue
  change (∑ i∈Finset.range (M+1),signedScaledDiagonalPair b n ψ i)-signedDiagonalTailBound b M n-B n≤_
  have htail' := (abs_le.mp htail).1
  have hoff' := (abs_le.mp hoff).1
  linarith only [htail',hoff']

/-- Exact BL functional asymptotic for arbitrary real weights summable
with an absolute logarithmic moment. -/
theorem signed_BL_norm_exact_limit (b : ℕ→ℝ) (hSb : Summable (fun i=>|b i|))
    (hLb : Summable (fun i=>|b i| *Real.log ((i:ℝ)+1))) :
    Tendsto (fun n : ℕ=>blScale n*signedBLNorm b n) atTop (𝓝 (signedBLConstant b)) := by
  obtain ⟨B,hB⟩ := signedOffdiagEnvelope_exists b hSb hLb
  have hLlim : Tendsto (fun M=>signedGridPrefixLimit b M-signedDiagonalTailLimit b M) atTop (𝓝 (signedBLConstant b)) := by
    simpa only [sub_zero] using (signedGridPrefixLimit_tendsto b hSb).sub (signedDiagonalTailLimit_tendsto_zero b hSb)
  have hUlim : Tendsto (fun n=>signedDiagonalUniformBound b n+B n) atTop (𝓝 (signedBLConstant b)) := by
    simpa only [add_zero] using (signedDiagonalUniformBound_tendsto b).add hB.1
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    obtain ⟨M,hM⟩ := (hLlim.eventually_const_lt ha).exists
    have hl : Tendsto (signedGridLowerEnvelope b B M) atTop (𝓝 (signedGridPrefixLimit b M-signedDiagonalTailLimit b M)) := by
      unfold signedGridLowerEnvelope
      simpa only [sub_zero,Pi.sub_def] using ((signedGridPrefixValue_tendsto b M).sub
        (signedDiagonalTailBound_tendsto b M)).sub hB.1
    filter_upwards [hl.eventually_const_lt hM,eventually_ge_atTop (2:ℕ)] with n hn1 hn
    exact hn1.trans_le (signed_grid_lower b hSb B hB M n hn)
  · intro a ha
    filter_upwards [hUlim.eventually_lt_const ha,eventually_ge_atTop (2:ℕ)] with n hn1 hn
    exact (signedBL_norm_scaled_upper b hSb B hB n hn).2.trans_lt hn1

/-- Nonzero coefficient families have a strictly positive asymptotic
constant, so the logarithmic order is sharp. -/
theorem signedBLConstant_pos (b : ℕ→ℝ) (hSb : Summable (fun i=>|b i|))
    (hNZ : ∃ i, b i≠0) : 0<signedBLConstant b := by
  obtain ⟨i,hi⟩ := hNZ
  have hpos : 0<signedDiagonalCoeff b i := by
    unfold signedDiagonalCoeff
    exact div_pos (sq_pos_of_ne_zero hi) (by positivity)
  have hle := (signedDiagonalCoeff_summable b hSb).le_tsum i
    (fun j _=>by unfold signedDiagonalCoeff; positivity)
  unfold signedBLConstant
  exact div_pos (hpos.trans_le hle) (by positivity)

#print axioms signed_BL_norm_exact_limit
#print axioms signedBLConstant_pos
end SineSharpLower
