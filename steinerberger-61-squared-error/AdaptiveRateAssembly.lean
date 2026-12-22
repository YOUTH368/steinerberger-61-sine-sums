/- SPDX-License-Identifier: MIT -/
import AdaptiveSecondSum
set_option warningAsError true
noncomputable section
open Filter Topology
open scoped Topology
namespace SineSquareTail

def adaptiveErrorModel (n M : ℕ) (p : ℝ) : ℝ :=
  1/(M:ℝ)+(n:ℝ)^(1-p)*(M:ℝ)^(p-1)+
  denominatorPowerSum M (linearFirstExponent p)/(n:ℝ)+
  adaptiveLinearSecondSum n M p/(n:ℝ)+1/(n:ℝ)

/-- All denominator weighted linear and nonlinear cutoff terms obey the
strong exponent (p−1)/p. p=2 is handled by the separate stronger
quadratic theorem, so this uses the p≠2 local integral formulas. -/
theorem adaptiveErrorModel_eventual_rate {p : ℝ} (hp : 1<p) (hp2 : p≠2) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      adaptiveErrorModel n (adaptiveModeCutoff n p) p≤C*(n:ℝ)^(-adaptiveExponent p) := by
  let α := adaptiveExponent p
  let C1 := powerSeriesConst (linearFirstExponent p-linearFirstSlackPower p)
  have hC1 : 0≤C1 := powerSeriesConst_nonneg _
  obtain ⟨hα,hα1,hαp,_,_,_⟩ := adaptiveExponent_arithmetic p hp
  change 0<α at hα
  change α<1 at hα1
  change α<p-1 at hαp
  have hnα := (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have hnβ := (tendsto_rpow_atTop (show 0<1-α by linarith)).comp tendsto_natCast_atTop_atTop
  have h8 : ∀ᶠ n : ℕ in atTop, 8≤(n:ℝ)^α := hnα.eventually (eventually_ge_atTop 8)
  have h4 : ∀ᶠ n : ℕ in atTop, 4≤(n:ℝ)^(1-α) := hnβ.eventually (eventually_ge_atTop 4)
  by_cases hsmall : p<2
  · let C2 := powerSeriesConst ((linearSecondExponent p-(2-p))-(2-p))/(2-p)
    have hC2 : 0≤C2 := div_nonneg (powerSeriesConst_nonneg _) (by linarith)
    refine ⟨10+C1+C2,by linarith,?_⟩
    filter_upwards [eventually_ge_atTop 1,h8,h4] with n hn hlarge hQlarge
    let M := adaptiveModeCutoff n p
    have hn0 : 0<n := by omega
    have hnR : (1:ℝ)≤n := by exact_mod_cast hn
    obtain ⟨hM,_,_,_,_,hR⟩ := adaptive_cutoff_constraints n hn p hp hlarge hQlarge
    obtain ⟨hrec,hnear,hnrec⟩ := adaptive_cutoff_terms n hn p hp hlarge hQlarge
    have hfirst := adaptive_linear_first_bound n hn p hp hlarge hQlarge
    have hsecond := adaptive_linear_second_small_p n M hn0 hM (hR hsmall.le) p hp hsmall
    have hsecond' : adaptiveLinearSecondSum n M p/(n:ℝ)≤C2*(n:ℝ)^(-α) := by
      exact hsecond.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hnR (by linarith)) hC2)
    change 1/(M:ℝ)≤8*(n:ℝ)^(-α) at hrec
    change (n:ℝ)^(1-p)*(M:ℝ)^(p-1)≤(n:ℝ)^(-α) at hnear
    change 1/(n:ℝ)≤(n:ℝ)^(-α) at hnrec
    change denominatorPowerSum M (linearFirstExponent p)/(n:ℝ)≤C1*(n:ℝ)^(-α) at hfirst
    unfold adaptiveErrorModel
    change _ ≤ (10+C1+C2)*(n:ℝ)^(-α)
    linarith
  · have hbig : 2<p := lt_of_le_of_ne (le_of_not_gt hsmall) (Ne.symm hp2)
    let C2 := powerSeriesConst (linearSecondExponent p)/(p-2)
    have hC2 : 0≤C2 := div_nonneg (powerSeriesConst_nonneg _) (by linarith)
    refine ⟨10+C1+C2,by linarith,?_⟩
    filter_upwards [eventually_ge_atTop 1,h8,h4] with n hn hlarge hQlarge
    let M := adaptiveModeCutoff n p
    have hn0 : 0<n := by omega
    obtain ⟨hM,_,_,_,_,_⟩ := adaptive_cutoff_constraints n hn p hp hlarge hQlarge
    obtain ⟨hrec,hnear,hnrec⟩ := adaptive_cutoff_terms n hn p hp hlarge hQlarge
    have hfirst := adaptive_linear_first_bound n hn p hp hlarge hQlarge
    have hsecond := adaptive_linear_second_large_p n M hn0 hM p hbig
    have hsecond' : adaptiveLinearSecondSum n M p/(n:ℝ)≤C2*(n:ℝ)^(-α) := by
      exact hsecond.trans (by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hnrec) hC2)
    change 1/(M:ℝ)≤8*(n:ℝ)^(-α) at hrec
    change (n:ℝ)^(1-p)*(M:ℝ)^(p-1)≤(n:ℝ)^(-α) at hnear
    change 1/(n:ℝ)≤(n:ℝ)^(-α) at hnrec
    change denominatorPowerSum M (linearFirstExponent p)/(n:ℝ)≤C1*(n:ℝ)^(-α) at hfirst
    unfold adaptiveErrorModel
    change _ ≤ (10+C1+C2)*(n:ℝ)^(-α)
    linarith

#print axioms adaptiveErrorModel_eventual_rate
end SineSquareTail
