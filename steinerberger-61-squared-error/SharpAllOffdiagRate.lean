/- SPDX-License-Identifier: MIT -/
import SharpCoprimeTestRate
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set intervalIntegral Finset
namespace SineSharpLower
open Stein61 Stein61Rate SineSquareTail SineSharpPair

theorem actual_distinct_pair_test_eventual_rate (m l : ℕ) (hm : 0<m) (hl : 0<l) (hml : m≠l)
    (G : ℝ) (hG : 0≤G) (L : NNReal) :
    ∃ K : ℝ, 0≤K ∧ ∃ N : ℕ, ∀ n≥N, ∀ (ψ : ℝ→ℝ) (_hψ : LipschitzWith L ψ)
      (_hper : Function.Periodic ψ 1) (_hbψ : ∀ x, |ψ x|≤G),
      |(n:ℝ)*(∫ x in (0:ℝ)..1, ψ x*actualTailPair n m l x) -
       ((m.gcd l):ℝ)/(2*max (m:ℝ) l)*reducedGridTest (m.gcd l) ψ 0|≤K/(n:ℝ) := by
  let g := m.gcd l
  let a := m/g
  let b := l/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hm
  have hgR : 0<(g:ℝ) := Nat.cast_pos.mpr hg
  have hga : g*a=m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m l)
  have hgb : g*b=l := Nat.mul_div_cancel' (Nat.gcd_dvd_right m l)
  have ha : 0<a := Nat.div_pos (Nat.gcd_le_left l hm) hg
  have hb : 0<b := Nat.div_pos (Nat.gcd_le_right m hl) hg
  have hab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg

  have hne : a≠b := by intro h; exact hml (by rw [← hga,← hgb,h])
  obtain ⟨K,hK,hbound⟩ := coprime_actual_pair_test_rate a b ha hb hne hab G hG L
  refine ⟨K,hK,max 2 (2*a*b),?_⟩
  intro n hnN ψ hψ hper hbψ
  have hn : 2≤n := (le_max_left _ _).trans hnN
  have hnD : 2*a*b≤n := (le_max_right _ _).trans hnN
  have hK := actualTailPair_periodic n a b
  have hEq (x : ℝ) : actualTailPair n a b ((g:ℝ)*x)=actualTailPair n m l x := by
    unfold actualTailPair
    have h1 : (a:ℝ)*(g:ℝ)=(m:ℝ) := by exact_mod_cast (mul_comm a g).trans hga
    have h2 : (b:ℝ)*(g:ℝ)=(l:ℝ) := by exact_mod_cast (mul_comm b g).trans hgb
    rw [← mul_assoc,← mul_assoc,h1,h2]
  have hI (u v : ℝ) : IntervalIntegrable (fun x=>ψ x*actualTailPair n a b ((g:ℝ)*x)) volume u v := by
    simp_rw [hEq]
    exact actualTailPair_test_integrable n m l hn hm hl ψ hψ.continuous.measurable G hbψ u v
  have hI' (j : ℕ) (hj : j<g) : IntervalIntegrable (fun x=>ψ ((x+(j:ℝ))/(g:ℝ))*actualTailPair n a b x) volume 0 1 :=
    actualTailPair_test_integrable n a b hn ha hb _ (hψ.continuous.measurable.comp (by fun_prop)) G (fun _=>hbψ _) 0 1
  have hfold := reducedGridTest_fold g hg ψ (actualTailPair n a b) hK hI hI'
  simp_rw [hEq] at hfold
  have hLip (x y : ℝ) : |ψ x-ψ y|≤(L:ℝ)*|x-y| := by
    simpa only [Real.dist_eq] using hψ.dist_le_mul x y
  have hRlip : LipschitzWith L (reducedGridTest g ψ) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq]
    refine (reducedGridTest_lip g hg ψ (L:ℝ) (by positivity) hLip x y).trans ?_
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact div_le_self (by positivity) (by exact_mod_cast hg)
  have hTest := hbound (reducedGridTest g ψ) hRlip (reducedGridTest_periodic g hg ψ hper)
    (reducedGridTest_abs_le g hg ψ G hG hbψ) n hn hnD
  have hgc : Int.gcd a b=1 := by
    rw [Int.gcd_natCast_natCast]
    exact hab
  rw [hgc] at hTest
  simp only [Nat.cast_one] at hTest
  have hmax : max (m:ℝ) l=(g:ℝ)*max (a:ℝ) b := by
    rw [← hga,← hgb,Nat.cast_mul,Nat.cast_mul,← mul_max_of_nonneg _ _ hgR.le]
  have hcoef : (g:ℝ)/(2*max (m:ℝ) l)=(1:ℝ)/(2*max (a:ℝ) b) := by
    rw [hmax]
    have hM : 0<max (a:ℝ) b := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    field_simp [hgR.ne',hM.ne']
  change |(n:ℝ)*(∫ x in (0:ℝ)..1, ψ x*actualTailPair n m l x) -
    (g:ℝ)/(2*max (m:ℝ) l)*reducedGridTest g ψ 0|≤_
  rw [hcoef,hfold]
  exact hTest
#print axioms actual_distinct_pair_test_eventual_rate
end SineSharpLower
