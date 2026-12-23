/- SPDX-License-Identifier: MIT -/
import ActualSubquadraticPairIntegral
set_option warningAsError true
noncomputable section
open Set Finset MeasureTheory Filter
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

/-- Indicator-supported majorant for the selected nearer a-grid branch,
using only noncommon positive numerators. -/
def subquadraticBranchMajorant (n a b : ℕ) (r x : ℝ) : ℝ :=
  ∑ j∈Finset.Ico 1 a,
    (nearestPairCell a j).indicator
      (fun y => (n:ℝ)^(1-2*r)*(circleGap ((b:ℝ)*(j:ℝ)/(a:ℝ)))^(-r)*
        |(a:ℝ)*y-(j:ℝ)|^(-r)) x

theorem subquadraticBranchMajorant_nonneg (n a b : ℕ) (r x : ℝ) :
    0≤ subquadraticBranchMajorant n a b r x := by
  unfold subquadraticBranchMajorant
  apply Finset.sum_nonneg
  intro j _
  by_cases hx : x∈nearestPairCell a j
  · rw [indicator_of_mem hx]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg (circleGap_bounds _).1 _)) (Real.rpow_nonneg (abs_nonneg _) _)
  · rw [indicator_of_notMem hx]

theorem subquadraticBranchMajorant_integrable (n a b : ℕ) (ha : 0<a) (r : ℝ) (hr1 : r<1) :
    Integrable (subquadraticBranchMajorant n a b r) volume := by
  unfold subquadraticBranchMajorant
  apply integrable_finsetSum
  intro j _
  exact (integrable_indicator_iff (nearestPairCell_measurable a j)).2
    ((nearestPairCell_reciprocal_power_integrable a j ha r hr1).const_mul _)

theorem subquadraticBranchMajorant_integral (n a b : ℕ) (ha : 0<a) (hc : a.Coprime b)
    (r : ℝ) (hr : 0<r) (hr1 : r<1) :
    (∫ x,subquadraticBranchMajorant n a b r x) ≤
      (n:ℝ)^(1-2*r)*(4*(1/2:ℝ)^(1-r)/(1-r)^2) := by
  have haR : 0<(a:ℝ) := Nat.cast_pos.mpr ha
  have hd : 0<1-r := by linarith
  have hi (j : ℕ) : Integrable ((nearestPairCell a j).indicator
      (fun y=> (n:ℝ)^(1-2*r)*(circleGap ((b:ℝ)*(j:ℝ)/(a:ℝ)))^(-r)*
         |(a:ℝ)*y-(j:ℝ)|^(-r))) volume :=
    (integrable_indicator_iff (nearestPairCell_measurable a j)).2
      ((nearestPairCell_reciprocal_power_integrable a j ha r hr1).const_mul _)
  unfold subquadraticBranchMajorant
  rw [integral_finsetSum _ (fun j _=>hi j)]
  have he (j : ℕ) :
      (∫ x, (nearestPairCell a j).indicator
      (fun y=> (n:ℝ)^(1-2*r)*(circleGap ((b:ℝ)*(j:ℝ)/(a:ℝ)))^(-r)*
        |(a:ℝ)*y-(j:ℝ)|^(-r)) x) =
        ((n:ℝ)^(1-2*r)*(2*(1/2:ℝ)^(1-r)/((a:ℝ)*(1-r))))*
          (circleGap ((b:ℝ)*(j:ℝ)/(a:ℝ)))^(-r) := by
    rw [MeasureTheory.integral_indicator (nearestPairCell_measurable a j),integral_const_mul,
      nearestPairCell_reciprocal_power_integral a j ha r hr1]
    ring
  simp_rw [he,←Finset.mul_sum]
  calc
    _ ≤ ((n:ℝ)^(1-2*r)*(2*(1/2:ℝ)^(1-r)/((a:ℝ)*(1-r))))*(2*(a:ℝ)/(1-r)) :=
      mul_le_mul_of_nonneg_left (actualCoprimeResidue_subquadratic a b ha hc r hr hr1) (by positivity)
    _ = _ := by field_simp [haR.ne',hd.ne'];ring

/-- Selected-numerator version of the noncommon branch majorization.
The point x at the selected cell center is excluded, as it is null. -/
theorem subquadratic_branch_majorized (n a b j : ℕ) (hn : 0<n) (ha : 0<a) (hb : 0<b)
    (hc : a.Coprime b) (hj : 0<j) (hja : j<a) (r : ℝ) (hr : 0<r)
    (x : ℝ) (hx : x≠(j:ℝ)/(a:ℝ))
    (hnear : |x-(j:ℝ)/(a:ℝ)|=circleGap ((a:ℝ)*x)/(a:ℝ))
    (hclosest : circleGap ((a:ℝ)*x)/(a:ℝ)≤ circleGap ((b:ℝ)*x)/(b:ℝ)) :
    (n:ℝ)*(|cosTailError n ((a:ℝ)*x)| * |cosTailError n ((b:ℝ)*x)|)^r ≤
      subquadraticBranchMajorant n a b r x := by
  have hcell := nearestGrid_in_cell a j ha x hnear
  have h := subquadratic_noncommon_pointwise n a b j hn ha hb hc hj hja r hr x hx hnear hclosest
  refine h.trans ?_
  unfold subquadraticBranchMajorant
  let f (k : ℕ) := (nearestPairCell a k).indicator
      (fun y => (n:ℝ)^(1-2*r)*(circleGap ((b:ℝ)*(k:ℝ)/(a:ℝ)))^(-r)*
        |(a:ℝ)*y-(k:ℝ)|^(-r)) x
  have he : f j=(n:ℝ)^(1-2*r)* |(a:ℝ)*x-(j:ℝ)|^(-r)*
      (circleGap ((b:ℝ)*(j:ℝ)/(a:ℝ)))^(-r) := by
    unfold f
    rw [indicator_of_mem hcell]
    ring
  change _≤∑ k∈Finset.Ico 1 a,f k
  rw [←he]
  apply Finset.single_le_sum _ (Finset.mem_Ico.mpr ⟨hj,hja⟩)
  intro k _
  unfold f
  by_cases hk : x∈nearestPairCell a k
  · rw [indicator_of_mem hk]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg (circleGap_bounds _).1 _)) (Real.rpow_nonneg (abs_nonneg _) _)
  · rw [indicator_of_notMem hk]

/-- A measurable subset is covered by the noncommon nearer-grid branches
when, almost everywhere, one of the selected numerators is internal and
its grid is physically nearer. This formulation does not choose a
particular tie-breaking rule; a concrete nearest-root selector can
supply the almost-everywhere condition. -/
def subquadraticPairCovered (a b : ℕ) (s : Set ℝ) : Prop :=
  ∀ᵐ x ∂volume.restrict s,
    (∃ j : ℕ, 0<j ∧ j<a ∧ x≠(j:ℝ)/(a:ℝ) ∧
      |x-(j:ℝ)/(a:ℝ)|=circleGap ((a:ℝ)*x)/(a:ℝ) ∧
      circleGap ((a:ℝ)*x)/(a:ℝ)≤ circleGap ((b:ℝ)*x)/(b:ℝ)) ∨
    (∃ j : ℕ, 0<j ∧ j<b ∧ x≠(j:ℝ)/(b:ℝ) ∧
      |x-(j:ℝ)/(b:ℝ)|=circleGap ((b:ℝ)*x)/(b:ℝ) ∧
      circleGap ((b:ℝ)*x)/(b:ℝ)≤ circleGap ((a:ℝ)*x)/(a:ℝ))

/-- Full coprime integrated noncommon actual pair estimate, on any
measurable set covered by the two noncommon selected-numerator branches.
The resulting bound is independent of a,b, and has scaling n^(1-2r). -/
theorem subquadratic_pair_integral_covered (n a b : ℕ) (hn : 0<n) (ha : 0<a) (hb : 0<b)
    (hc : a.Coprime b) (r : ℝ) (hr : 0<r) (hr1 : r<1)
    (s : Set ℝ) (hcover : subquadraticPairCovered a b s) :
    (∫ x in s,(n:ℝ)*(|cosTailError n ((a:ℝ)*x)| * |cosTailError n ((b:ℝ)*x)|)^r)≤
      (n:ℝ)^(1-2*r)*(8*(1/2:ℝ)^(1-r)/(1-r)^2) := by
  let F (x : ℝ) := (n:ℝ)*(|cosTailError n ((a:ℝ)*x)| * |cosTailError n ((b:ℝ)*x)|)^r
  let H (x : ℝ) := subquadraticBranchMajorant n a b r x + subquadraticBranchMajorant n b a r x
  have hHI : Integrable H volume :=
    (subquadraticBranchMajorant_integrable n a b ha r hr1).add
      (subquadraticBranchMajorant_integrable n b a hb r hr1)
  have hHs : IntegrableOn H s volume := hHI.integrableOn
  have hbound : F≤ᵐ[volume.restrict s] H := by
    unfold subquadraticPairCovered at hcover
    filter_upwards [hcover] with x hx
    rcases hx with ⟨j,hj,hja,hxj,hnear,hclose⟩|⟨j,hj,hjb,hxj,hnear,hclose⟩
    · exact (subquadratic_branch_majorized n a b j hn ha hb hc hj hja r hr x hxj hnear hclose).trans
        (le_add_of_nonneg_right (subquadraticBranchMajorant_nonneg n b a r x))
    · unfold F
      rw [mul_comm |cosTailError n ((a:ℝ)*x)| |cosTailError n ((b:ℝ)*x)|]
      exact (subquadratic_branch_majorized n b a j hn hb ha hc.symm hj hjb r hr x hxj hnear hclose).trans
        (le_add_of_nonneg_left (subquadraticBranchMajorant_nonneg n a b r x))
  have hmeas : Measurable F := by
    unfold F cosTailError Stein61.cosHarmonic
    fun_prop
  have hFI : IntegrableOn F s volume := by
    apply hHs.mono' hmeas.aestronglyMeasurable
    filter_upwards [hbound] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold F;positivity)]
    exact hx
  have h1 := integral_mono_ae hFI hHs hbound
  have h2 : (∫ x in s,H x)≤∫ x,H x := by
    calc
      _ ≤ ∫ x in (Set.univ : Set ℝ), H x := setIntegral_mono_set hHI.integrableOn
        (Eventually.of_forall fun x => add_nonneg (subquadraticBranchMajorant_nonneg n a b r x)
          (subquadraticBranchMajorant_nonneg n b a r x))
        (Eventually.of_forall fun x _ => mem_univ x)
      _ = _ := setIntegral_univ
  refine h1.trans (h2.trans ?_)
  unfold H
  rw [integral_add (subquadraticBranchMajorant_integrable n a b ha r hr1)
    (subquadraticBranchMajorant_integrable n b a hb r hr1)]
  have h3 := subquadraticBranchMajorant_integral n a b ha hc r hr hr1
  have h4 := subquadraticBranchMajorant_integral n b a hb hc.symm r hr hr1
  exact (add_le_add h3 h4).trans_eq (by ring)

#print axioms subquadraticBranchMajorant_integral
#print axioms subquadratic_branch_majorized
#print axioms subquadratic_pair_integral_covered
end SineSquareTail
