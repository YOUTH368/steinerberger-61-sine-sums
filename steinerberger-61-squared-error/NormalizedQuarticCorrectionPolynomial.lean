/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticProfileLocal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter intervalIntegral Finset
namespace NormalizedQuarticGap
open SineSquareTail Stein61Rate

def cosTerm (z:ℝ) (n:ℕ) := z^(2*n)/(Nat.factorial (2*n):ℝ)
def correctionPolynomial (z:ℝ) (N:ℕ) : ℝ :=
  ∑ j∈Finset.range N,(-1:ℝ)^j*z^(2*(j+1))/((2*(j+1):ℕ):ℝ)/(Nat.factorial (2*(j+1)):ℝ)

theorem cosTerm_tail_ratio (z:ℝ) (hz:0≤z) (hz16:z≤16) (n:ℕ) (hn:32≤n) :
    cosTerm z (n+1)≤(1/2)*cosTerm z n := by
  have hR : (32:ℝ)≤n := by exact_mod_cast hn
  have hden : 0<(Nat.factorial (2*n):ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hA : 0<(2*(n:ℝ)+1) := by positivity
  have hB : 0<(2*(n:ℝ)+2) := by positivity
  have hsq : z^2≤256 := by nlinarith
  have hprod : z^2≤(1/2)*(2*(n:ℝ)+2)*(2*(n:ℝ)+1) := by nlinarith
  have hf : (Nat.factorial (2*(n+1)):ℝ)=
      (2*(n:ℝ)+2)*(2*(n:ℝ)+1)*(Nat.factorial (2*n):ℝ) := by
    rw [show 2*(n+1)=2*n+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
    push_cast
    ring
  have he : cosTerm z (n+1)=cosTerm z n*(z^2/((2*(n:ℝ)+2)*(2*(n:ℝ)+1))) := by
    unfold cosTerm
    rw [hf,show 2*(n+1)=2*n+2 by omega,pow_add]
    field_simp
  rw [he]
  calc
    _≤cosTerm z n*(1/2) := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (mul_pos hB hA)).2 (by linarith)) (by unfold cosTerm; positivity)
    _=_ := by rw [mul_comm]

theorem cosTerm_tail_geometric (z:ℝ) (hz:0≤z) (hz16:z≤16) (k:ℕ) :
    cosTerm z (k+32)≤cosTerm z 32*(1/2:ℝ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k+1+32=(k+32)+1 by omega]
    calc
      _≤(1/2)*cosTerm z (k+32) := cosTerm_tail_ratio z hz hz16 _ (by omega)
      _≤(1/2)*(cosTerm z 32*(1/2)^k) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _=_ := by rw [pow_succ]; ring

theorem cosPolynomial_error (z:ℝ) (hz:0≤z) (hz16:z≤16) :
    |Real.cos z - (∑ j∈Finset.range 32,(-1:ℝ)^j*z^(2*j)/(Nat.factorial (2*j):ℝ))|≤2*cosTerm z 32 := by
  let f := fun n:ℕ=>(-1:ℝ)^n*z^(2*n)/(Nat.factorial (2*n):ℝ)
  have hs := (Real.hasSum_cos z).summable
  have he : Real.cos z=∑' n:ℕ,f n := Real.cos_eq_tsum z
  rw [he,←hs.sum_add_tsum_nat_add 32]
  change |(∑ j∈Finset.range 32,f j)+(∑' j:ℕ,f (j+32))-(∑ j∈Finset.range 32,f j)|≤_
  rw [add_sub_cancel_left]
  have hmajor : Summable (fun n:ℕ=>cosTerm z 32*(1/2:ℝ)^n) :=
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖<1)).mul_left _
  have hle : ∀ n:ℕ,|f (n+32)| ≤ cosTerm z 32*(1/2:ℝ)^n := by
    intro n
    unfold f
    rw [abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_pow,abs_of_nonneg hz,abs_of_nonneg (by positivity : 0≤(Nat.factorial (2*(n+32)):ℝ))]
    exact cosTerm_tail_geometric z hz hz16 n
  have hnorm := hmajor.of_nonneg_of_le (fun n=>abs_nonneg _) hle
  have h := norm_tsum_le_tsum_norm (f:=fun n:ℕ=>f (n+32)) (by simpa only [Real.norm_eq_abs] using hnorm)
  rw [Real.norm_eq_abs] at h
  simp only [Real.norm_eq_abs] at h
  refine h.trans ?_
  refine (hnorm.tsum_le_tsum hle hmajor).trans_eq ?_
  rw [tsum_mul_left,tsum_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖<1)]
  ring

#print axioms cosPolynomial_error
end NormalizedQuarticGap
