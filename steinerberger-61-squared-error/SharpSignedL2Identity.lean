/- SPDX-License-Identifier: MIT -/
import SharpSignedOffdiagUniform
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set intervalIntegral
open scoped ENNReal InnerProductSpace
namespace SineSharpLower
open Stein61 Stein61Rate Stein61Fourier Stein61Global Stein61AlmostEverywhere SineSquareTail SineSharpPair

/-- A signed absolutely summable actual cosine-tail combination. -/
def signedTailError (b : ℕ→ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑' i,b i*cosTailError n (((i:ℝ)+1)*x)

def signedTailTermL2 (b : ℕ→ℝ) (n i : ℕ) : UnitL2 :=
  (-b i) • cosineTail (i+1) n

def signedTailL2 (b : ℕ→ℝ) (n : ℕ) : UnitL2 :=
  ∑' i,signedTailTermL2 b n i

theorem signedTailTermL2_summable_norm (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|)) (n : ℕ) :
    Summable (fun i=>‖signedTailTermL2 b n i‖) := by
  apply hb.of_nonneg_of_le (fun _=>norm_nonneg _)
  intro i
  rw [signedTailTermL2,norm_smul,Real.norm_eq_abs,abs_neg]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (norm_cosineTail_le_one (Nat.succ_pos i) n) (abs_nonneg (b i))

theorem ae_signedTailTermL2 (b : ℕ→ℝ) (n i : ℕ) :
    (signedTailTermL2 b n i : ℝ→ℝ)=ᵐ[unitMeasure] fun x=>b i*cosTailError n (((i:ℝ)+1)*x) := by
  unfold signedTailTermL2
  filter_upwards [Lp.coeFn_smul (-b i) (cosineTail (i+1) n),
    ae_cosineTail_eq_neg_cosTailError i n] with x hx ht
  rw [hx]
  change (-b i)*(cosineTail (i+1) n) x=_
  rw [ht]
  ring

theorem ae_signedTailError_eq_L2 (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|)) (n : ℕ) :
    signedTailError b n=ᵐ[unitMeasure] (signedTailL2 b n : ℝ→ℝ) := by
  have hs : (∑' m, ‖signedTailTermL2 b n m‖ₑ) ≠ ∞ :=
    tsum_enorm_ne_top_iff_summable_norm.2 (signedTailTermL2_summable_norm b hb n)
  unfold signedTailError signedTailL2
  filter_upwards [Lp.coeFn_tsum hs, ae_all_iff.2 (ae_signedTailTermL2 b n)] with x hx hterm
  rw [hx]
  apply tsum_congr
  intro i
  exact (hterm i).symm

/-- Exact tested square of the actual signed series, expanded into all
pair inner products. -/
theorem signedTailMoment_test_eq_sum (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|)) (n : ℕ)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (G : ℝ) (hG : 0≤G) (hGψ : ∀ x, |ψ x|≤G) :
    (∫ x in (0:ℝ)..1,(signedTailError b n x)^2*ψ x)=
      ∑' z : ℕ×ℕ,⟪signedTailTermL2 b n z.1,testMulCLM ψ hψ G hG hGψ (signedTailTermL2 b n z.2)⟫_ℝ := by
  let F := signedTailL2 b n
  let T := testMulCLM ψ hψ G hG hGψ
  have hF := signedTailTermL2_summable_norm b hb n
  have hGnorm : Summable fun j=>‖T (signedTailTermL2 b n j)‖ := by
    apply (hF.mul_left ‖T‖).of_nonneg_of_le (fun _=>norm_nonneg _)
    exact fun j=>T.le_opNorm _
  have hg : (∑' i,T (signedTailTermL2 b n i))=T F :=
    (T.hasSum (Summable.of_norm hF).hasSum).tsum_eq
  rw [← sharp_mixed_inner_tsum _ _ hF hGnorm,hg]
  change _=⟪F,T F⟫_ℝ
  rw [inner_testMulCLM,intervalIntegral.integral_of_le zero_le_one]
  change (∫ x,(signedTailError b n x)^2*ψ x ∂unitMeasure)=_
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_signedTailError_eq_L2 b hb n] with x hx
  rw [hx]
  simp [pow_two,F]

/-- Signed grid functional converges absolutely for every bounded test,
without requiring nonnegative coefficients. -/
theorem signedGridEval_summable (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|)) (ψ : ℝ→ℝ)
    (G : ℝ) (hG : 0≤G) (hGψ : ∀ x, |ψ x|≤G) :
    Summable (fun z : ℕ×ℕ=>squareGridWeight b z *
      ∑ r∈Finset.range ((z.1+1).gcd (z.2+1)),ψ ((r:ℝ)/((z.1+1).gcd (z.2+1):ℕ))) := by
  let c := fun i=>|b i|
  have hs := (squareGridEval_summable c (fun _=>abs_nonneg _) hb ψ G hG hGψ).abs
  apply Summable.of_abs
  have he : (fun z : ℕ×ℕ=>|squareGridWeight b z *
      ∑ r∈Finset.range ((z.1+1).gcd (z.2+1)),ψ ((r:ℝ)/((z.1+1).gcd (z.2+1):ℕ))|)=
      (fun z : ℕ×ℕ=>|squareGridWeight c z *
      ∑ r∈Finset.range ((z.1+1).gcd (z.2+1)),ψ ((r:ℝ)/((z.1+1).gcd (z.2+1):ℕ))|) := by
    funext z
    unfold squareGridWeight c
    have hd : 0≤2*max ((z.1:ℝ)+1) ((z.2:ℝ)+1) := by positivity
    simp only [abs_mul,abs_div,abs_abs,abs_of_nonneg hd]
  rw [he]
  exact hs

#print axioms ae_signedTailError_eq_L2
#print axioms signedTailMoment_test_eq_sum
#print axioms signedGridEval_summable
end SineSharpLower
