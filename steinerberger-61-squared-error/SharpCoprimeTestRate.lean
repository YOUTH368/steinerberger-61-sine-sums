/- SPDX-License-Identifier: MIT -/
import SharpCoprimeOffdiagRate
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set intervalIntegral Finset
namespace SineSharpLower
open Stein61 Stein61Rate SineSquareTail

theorem coprime_actual_pair_test_rate (a b : ℕ) (ha : 0<a) (hb : 0<b) (hab : a≠b) (hc : a.Coprime b)
    (G : ℝ) (hG : 0≤G) (L : NNReal) :
    ∃ K : ℝ, 0≤K ∧ ∀ (ψ : ℝ→ℝ) (_hψ : LipschitzWith L ψ)
      (_hp : Function.Periodic ψ 1) (_hψval : ∀ x, |ψ x|≤G) (n : ℕ)
      (_hn : 2≤n) (_hnD : 2*a*b≤n),
      |(n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*actualTailPair n a b x)-((Int.gcd a b):ℝ)/(2*max (a:ℝ) b)*ψ 0|≤K/(n:ℝ) := by
  obtain ⟨K,hK,hKbound⟩ := coprime_actual_offdiag_rate a b ha hb hab hc (2*G) (by positivity) L
  refine ⟨K+4*G,by positivity,?_⟩
  intro ψ hψ hp hψval n hn hnD
  let γ := ((Int.gcd a b):ℝ)/(2*max (a:ℝ) b)
  let R := fun x=>ψ x-ψ 0
  have hI := actualTailPair_test_integrable n a b hn ha hb ψ hψ.continuous.measurable G hψval 0 1
  have hJ := actualTailPair_test_integrable n a b hn ha hb (fun _=>ψ 0) measurable_const G (fun _=>hψval _) 0 1
  have hd : (n:ℝ)*(∫ x in (0:ℝ)..1, ψ x*actualTailPair n a b x)-γ*ψ 0 =
    (n:ℝ)*(∫ x in (0:ℝ)..1,R x*actualTailPair n a b x) +
      ψ 0*((n:ℝ)*(∫ x in (0:ℝ)..1,actualTailPair n a b x)-γ) := by
    simp_rw [R,sub_mul]
    rw [intervalIntegral.integral_sub hI hJ,intervalIntegral.integral_const_mul]
    ring
  have hRlip : LipschitzWith L R := by
    intro x y
    have h := hψ x y
    simpa [R,edist_dist,Real.dist_eq] using h
  have hRper : Function.Periodic R 1 := by intro x; simp only [R,hp x]
  have hRb (x : ℝ) : |R x|≤2*G := (abs_sub _ _).trans (by linarith [hψval x,hψval 0])
  have hdiff := hKbound R hRlip hRper (by simp [R]) hRb n hn hnD
  have hdiff' : |(n:ℝ)*(∫ x in (0:ℝ)..1,R x*actualTailPair n a b x)|≤K/(n:ℝ) := by
    simpa only [actualTailPair,mul_assoc] using hdiff
  have hMass := actualTailPair_mass n a b (by omega) ha hb hc
  have hmass : |ψ 0*((n:ℝ)*(∫ x in (0:ℝ)..1,actualTailPair n a b x)-γ)|≤4*G/(n:ℝ) := by
    rw [abs_mul]
    exact (mul_le_mul (hψval 0) hMass (abs_nonneg _) hG).trans_eq (by ring)
  rw [hd]
  exact (abs_add_le _ _).trans ((add_le_add hdiff' hmass).trans_eq (by ring))
#print axioms coprime_actual_pair_test_rate
end SineSharpLower
