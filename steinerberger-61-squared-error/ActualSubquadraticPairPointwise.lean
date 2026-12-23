/- SPDX-License-Identifier: MIT -/
import SharpPairPointwise
import SubquadraticResiduePower
set_option warningAsError true
noncomputable section
open Set Finset MeasureTheory
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global

/-- The reciprocal-power residue bound for actual real circle gaps, not
merely their modular arithmetic proxies. -/
theorem actualCoprimeResidue_subquadratic (a b : ℕ) (ha : 0<a) (hc : a.Coprime b)
    (r : ℝ) (hr : 0<r) (hr1 : r<1) :
    (∑ j∈Finset.Ico 1 a, (circleGap ((b:ℝ)*(j:ℝ)/(a:ℝ)))^(-r))≤
      2*(a:ℝ)/(1-r) := by
  calc
    _ = ∑ j∈Finset.Ico 1 a,((a:ℝ)/((min ((b*j)%a) (a-(b*j)%a):ℕ):ℝ))^r := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Real.rpow_neg_eq_inv_rpow,←Nat.cast_mul,inverse_circleGap_natRatio a (b*j) ha]
      rfl
    _ ≤ _ := SharpGrouping.coprime_reciprocal_distance_sum_le r hr hr1 a b ha hc

/-- Generic positive-gap algebra: if both scalar tails have reciprocal
gap upper bounds, the n-normalized product to exponent r has the exact
scaling n^(1-2r). -/
theorem subquadratic_gap_product_bound {n d e A B r : ℝ}
    (hn : 0<n) (hd : 0<d) (he : 0<e) (hA : 0≤ A) (hB : 0≤ B) (hr : 0<r)
    (h1 : n*d*A≤1) (h2 : n*e*B≤1) :
    n*(A*B)^r≤ n^(1-2*r)*d^(-r)*e^(-r) := by
  have hAd : A≤ n⁻¹*d⁻¹ := by
    calc
      A≤1/(n*d) := (le_div_iff₀ (mul_pos hn hd)).2 (by nlinarith only [h1])
      _ = _ := by field_simp [hn.ne',hd.ne']
  have hBe : B≤ n⁻¹*e⁻¹ := by
    calc
      B≤1/(n*e) := (le_div_iff₀ (mul_pos hn he)).2 (by nlinarith only [h2])
      _ = _ := by field_simp [hn.ne',he.ne']
  have hab : A*B≤(n⁻¹*d⁻¹)*(n⁻¹*e⁻¹) := mul_le_mul hAd hBe hB (by positivity)
  calc
    _ ≤ n*((n⁻¹*d⁻¹)*(n⁻¹*e⁻¹))^r :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg hA hB) hab hr.le) hn.le
    _ = n*(n^(-r)*d^(-r))*(n^(-r)*e^(-r)) := by
      rw [Real.mul_rpow (by positivity : 0≤ n⁻¹*d⁻¹) (by positivity : 0≤ n⁻¹*e⁻¹),
        Real.mul_rpow (by positivity : 0≤ n⁻¹) (by positivity : 0≤ d⁻¹),
        Real.mul_rpow (by positivity : 0≤ n⁻¹) (by positivity : 0≤ e⁻¹)]
      simp only [←Real.rpow_neg_eq_inv_rpow]
      ring
    _ = (n*n^(-r)*n^(-r))*d^(-r)*e^(-r) := by ring
    _ = _ := by
      rw [show n*n^(-r)*n^(-r)=n^(1:ℝ)*n^(-r)*n^(-r) by rw [Real.rpow_one],
        ←Real.rpow_add hn,←Real.rpow_add hn,show 1+ -r+ -r=1-2*r by ring]

/-- Actual noncommon, nearer a-grid branch. The only excluded points
are its own exact roots, which are Lebesgue-null. -/
theorem subquadratic_noncommon_pointwise (n a b j : ℕ) (hn : 0<n) (ha : 0<a) (hb : 0<b)
    (hc : a.Coprime b) (hj : 0<j) (hja : j<a) (r : ℝ) (hr : 0<r) (x : ℝ)
    (hx : x≠(j:ℝ)/(a:ℝ))
    (hnear : |x-(j:ℝ)/(a:ℝ)|=circleGap ((a:ℝ)*x)/(a:ℝ))
    (hclosest : circleGap ((a:ℝ)*x)/(a:ℝ)≤ circleGap ((b:ℝ)*x)/(b:ℝ)) :
    (n:ℝ)*(|cosTailError n ((a:ℝ)*x)| * |cosTailError n ((b:ℝ)*x)|)^r≤
      (n:ℝ)^(1-2*r)* |(a:ℝ)*x-(j:ℝ)|^(-r)*
        (circleGap ((b:ℝ)*(j:ℝ)/(a:ℝ)))^(-r) := by
  let d := circleGap ((a:ℝ)*x)
  let e := circleGap ((b:ℝ)*(j:ℝ)/(a:ℝ))
  let A := |cosTailError n ((a:ℝ)*x)|
  let B := |cosTailError n ((b:ℝ)*x)|
  have hnR : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have haR : 0<(a:ℝ) := Nat.cast_pos.mpr ha
  have hd : 0<d := by
    have h := abs_pos.mpr (sub_ne_zero.mpr hx)
    rw [hnear] at h
    by_contra! hnon
    have h' : circleGap ((a:ℝ)*x)/(a:ℝ)≤0 := div_nonpos_of_nonpos_of_nonneg hnon haR.le
    linarith
  have he : 0<e := coprime_noncommon_positive_gap a b j ha hc hj hja
  have hgap : e≤2*circleGap ((b:ℝ)*x) :=
    pair_noncommon_center_gap a b j ha hb x hnear hclosest
  have hA : (n:ℝ)*d*A≤1 := (cosTailError_times_gap_le n hn ((a:ℝ)*x)).trans (by norm_num)
  have hB : (n:ℝ)*e*B≤1 := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgap hnR.le) (abs_nonneg (cosTailError n ((b:ℝ)*x)))
    have h' := cosTailError_times_gap_le n hn ((b:ℝ)*x)
    change (n:ℝ)*circleGap ((b:ℝ)*x)*B≤1/2 at h'
    change (n:ℝ)*e*B≤(n:ℝ)*(2*circleGap ((b:ℝ)*x))*B at h
    linarith
  have hdEq : d=|(a:ℝ)*x-(j:ℝ)| := by
    calc
      d = (a:ℝ)* |x-(j:ℝ)/(a:ℝ)| := by
        rw [hnear]; dsimp [d]; field_simp [haR.ne']
      _ = |(a:ℝ)| * |x-(j:ℝ)/(a:ℝ)| := by rw [abs_of_pos haR]
      _ = |(a:ℝ)*(x-(j:ℝ)/(a:ℝ))| := (abs_mul _ _).symm
      _ = _ := by congr 1;field_simp [haR.ne']
  have h := subquadratic_gap_product_bound hnR hd he (abs_nonneg _) (abs_nonneg _) hr hA hB
  rw [hdEq] at h
  exact h

#print axioms actualCoprimeResidue_subquadratic
#print axioms subquadratic_gap_product_bound
#print axioms subquadratic_noncommon_pointwise
end SineSquareTail
