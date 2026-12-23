/- SPDX-License-Identifier: MIT -/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
set_option warningAsError true
noncomputable section
open Set Finset MeasureTheory intervalIntegral
namespace SineSharpPair

/-- Test obtained by exactly averaging the g copies after dilation by g. -/
def reducedGridTest (g : ℕ) (ψ : ℝ→ℝ) (x : ℝ) : ℝ :=
    (∑ j∈range g, ψ ((x+(j:ℝ))/(g:ℝ)))/(g:ℝ)

theorem reducedGridTest_periodic (g : ℕ) (hg : 0<g) (ψ : ℝ→ℝ)
    (hψ : Function.Periodic ψ 1) : Function.Periodic (reducedGridTest g ψ) 1 := by
  intro x
  unfold reducedGridTest
  congr 1
  have hgR : 0<(g:ℝ) := Nat.cast_pos.mpr hg
  have he : (∑ j∈range g, ψ ((x+1+(j:ℝ))/(g:ℝ))) =
      ∑ j∈range g, ψ ((x+((j+1:ℕ):ℝ))/(g:ℝ)) := by
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    push_cast
    ring
  rw [he]
  let f (j : ℕ) := ψ ((x+(j:ℝ))/(g:ℝ))
  change (∑ j∈range g,f (j+1))=∑ j∈range g,f j
  have hfg : f g=f 0 := by
    dsimp [f]
    push_cast
    rw [show (x+(g:ℝ))/(g:ℝ)=x/(g:ℝ)+1 by field_simp,hψ]
    ring_nf
  have hs := Finset.sum_range_succ' f g
  have ht := Finset.sum_range_succ f g
  rw [ht] at hs
  rw [hfg] at hs
  linarith

theorem reducedGridTest_abs_le (g : ℕ) (hg : 0<g) (ψ : ℝ→ℝ)
    (G : ℝ) (_hG : 0≤G) (hb : ∀ x, |ψ x|≤G) (x : ℝ) :
    |reducedGridTest g ψ x|≤G := by
  have hgR : 0<(g:ℝ) := Nat.cast_pos.mpr hg
  unfold reducedGridTest
  rw [abs_div,abs_of_pos hgR]
  apply (div_le_iff₀ hgR).2
  calc
    _ ≤ ∑ j∈range g, |ψ ((x+(j:ℝ))/(g:ℝ))| := by
       simpa only [Real.norm_eq_abs] using norm_sum_le (range g) (fun j => ψ ((x+(j:ℝ))/(g:ℝ)))
    _ ≤ ∑ _j∈range g,G := Finset.sum_le_sum fun j hj=>hb _
    _ = _ := by simp; ring

theorem reducedGridTest_lip (g : ℕ) (hg : 0<g) (ψ : ℝ→ℝ)
    (L : ℝ) (_hL : 0≤L) (hLip : ∀ x y, |ψ x-ψ y|≤L*|x-y|) (x y : ℝ) :
    |reducedGridTest g ψ x-reducedGridTest g ψ y|≤(L/(g:ℝ))*|x-y| := by
  have hgR : 0<(g:ℝ) := Nat.cast_pos.mpr hg
  unfold reducedGridTest
  rw [← sub_div,abs_div,abs_of_pos hgR,← Finset.sum_sub_distrib]
  apply (div_le_iff₀ hgR).2
  calc
    _ ≤ ∑ j∈range g,|ψ ((x+(j:ℝ))/(g:ℝ))-ψ ((y+(j:ℝ))/(g:ℝ))| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le (range g)
          (fun j=>ψ ((x+(j:ℝ))/(g:ℝ))-ψ ((y+(j:ℝ))/(g:ℝ)))
    _ ≤ ∑ j∈range g,L*(|x-y|/(g:ℝ)) := by
      apply Finset.sum_le_sum
      intro j hj
      have h := hLip ((x+(j:ℝ))/(g:ℝ)) ((y+(j:ℝ))/(g:ℝ))
      rw [← sub_div,show x+(j:ℝ)-(y+(j:ℝ))=x-y by ring,abs_div,abs_of_pos hgR] at h
      exact h
    _ = _ := by simp; ring

/-- Fold the test over all g copies of a one-periodic kernel. The local
integrability assumptions are deliberately stated on the two integrands,
so this lemma can be reused for any analytic kernel. -/
theorem reducedGridTest_fold (g : ℕ) (hg : 0<g) (ψ K : ℝ→ℝ)
    (hK : Function.Periodic K 1)
    (hI : ∀ a b : ℝ, IntervalIntegrable (fun x=>ψ x * K ((g:ℝ)*x)) volume a b)
    (hI' : ∀ j<g, IntervalIntegrable (fun x=>ψ ((x+(j:ℝ))/(g:ℝ))*K x) volume 0 1) :
    (∫ x in (0:ℝ)..1, ψ x*K ((g:ℝ)*x))=
      ∫ x in (0:ℝ)..1, reducedGridTest g ψ x*K x := by
  have hgR : 0<(g:ℝ) := Nat.cast_pos.mpr hg
  have hper (x : ℝ) (j : ℕ) : K (x+(j:ℝ))=K x := by
    simpa using hK.nat_mul j x
  let f (x : ℝ) := ψ x*K ((g:ℝ)*x)
  let a (j : ℕ) : ℝ := (j:ℝ)/(g:ℝ)
  have hs := sum_integral_adjacent_intervals (a:=a) (n:=g) (f:=f) (μ:=volume)
    (fun j hj=>hI (a j) (a (j+1)))
  have ha0 : a 0=0 := by simp [a]
  have haG : a g=1 := by simp [a,hgR.ne']
  rw [ha0,haG] at hs
  change (∫ x in (0:ℝ)..1,f x)=_
  rw [← hs]
  have hterm (j : ℕ) :
      (∫ x in a j..a (j+1), f x) = (g:ℝ)⁻¹*(∫ x in (0:ℝ)..1,
         ψ ((x+(j:ℝ))/(g:ℝ))*K x) := by
    have hh := integral_comp_div_add (a:=0) (b:=1) f hgR.ne' ((j:ℝ)/(g:ℝ))
    simp only [smul_eq_mul] at hh
    have he (x : ℝ) : f (x/(g:ℝ)+(j:ℝ)/(g:ℝ))=ψ ((x+(j:ℝ))/(g:ℝ))*K x := by
      dsimp [f]
      rw [show x/(g:ℝ)+(j:ℝ)/(g:ℝ)=(x+(j:ℝ))/(g:ℝ) by ring,
        show (g:ℝ)*((x+(j:ℝ))/(g:ℝ))=x+(j:ℝ) by field_simp,hper]
    have hl : (0:ℝ)/(g:ℝ)+(j:ℝ)/(g:ℝ)=a j := by simp [a]
    have hr : (1:ℝ)/(g:ℝ)+(j:ℝ)/(g:ℝ)=a (j+1) := by dsimp [a]; push_cast; ring
    rw [hl,hr] at hh
    simp_rw [he] at hh
    rw [hh,← mul_assoc,inv_mul_cancel₀ hgR.ne',one_mul]
  simp_rw [hterm]
  rw [← Finset.mul_sum,← intervalIntegral.integral_finsetSum (fun j hj=> hI' j (Finset.mem_range.mp hj))]
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext x
  unfold reducedGridTest
  rw [← Finset.sum_mul]
  ring

#print axioms reducedGridTest_periodic
#print axioms reducedGridTest_lip
#print axioms reducedGridTest_fold
end SineSharpPair
