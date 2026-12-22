/- SPDX-License-Identifier: MIT -/
import GeneralLpWindow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option warningAsError true
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

theorem centeredErrorPrefix_away_bound (M n : ℕ) (hn : 0 < n) (x κ : ℝ)
    (hκ : 0 < κ)
    (hgap : ∀ m < M, κ ≤ circleGap (((m:ℝ)+1)*x)) :
    |centeredErrorPrefix n M x| ≤ 2/(Real.pi*κ*(n:ℝ)) := by
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hsum : (∑ m ∈ Finset.range M, sineWeight m) ≤ 1/2 := by
    rw [← tsum_sineWeight_eq_half]
    exact summable_sineWeight.sum_le_tsum _ (fun m _ => sineWeight_nonneg m)
  have hscalar (m : ℕ) (hm : m ∈ Finset.range M) :
      |cosTailError n (((m:ℝ)+1)*x)| ≤ 1/(κ*(n:ℝ)) := by
    have hg := hκ.trans_le (hgap m (Finset.mem_range.mp hm))
    have h := (cosHarmonic_logSin_two_regimes n hn _ hg).1
    change |cosTailError n (((m:ℝ)+1)*x)| ≤ _ at h
    refine h.trans (one_div_le_one_div_of_le (by positivity) ?_)
    have hnn : (n:ℝ) ≤ ((n+1:ℕ):ℝ) := by push_cast; linarith
    calc
      _ ≤ circleGap (((m:ℝ)+1)*x)*(n:ℝ) :=
        mul_le_mul_of_nonneg_right (hgap m (Finset.mem_range.mp hm)) hnR.le
      _ ≤ 2*circleGap (((m:ℝ)+1)*x)*((n+1:ℕ):ℝ) :=
        mul_le_mul (by linarith) hnn hnR.le (by positivity)
  unfold centeredErrorPrefix
  rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 4/Real.pi)]
  have ht : |∑ m ∈ Finset.range M, sineWeight m*cosTailError n (((m:ℝ)+1)*x)| ≤
      (∑ m ∈ Finset.range M, sineWeight m)*(1/(κ*(n:ℝ))) := by
    calc
      _ ≤ ∑ m ∈ Finset.range M, |sineWeight m*cosTailError n (((m:ℝ)+1)*x)| := by
        simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.range M)
          (fun m => sineWeight m*cosTailError n (((m:ℝ)+1)*x))
      _ ≤ ∑ m ∈ Finset.range M, sineWeight m*(1/(κ*(n:ℝ))) := by
        apply Finset.sum_le_sum
        intro m hm
        rw [abs_mul,abs_of_nonneg (sineWeight_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hscalar m hm) (sineWeight_nonneg m)
      _ = _ := by rw [Finset.sum_mul]
  calc
    _ ≤ (4/Real.pi)*((∑ m ∈ Finset.range M, sineWeight m)*(1/(κ*(n:ℝ)))) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ ≤ (4/Real.pi)*((1/2)*(1/(κ*(n:ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum (by positivity)) (by positivity)
    _ = _ := by ring

/-- On any finite measure supported off resonances with uniform gap, the normalized
p-power finite-prefix mass against a bounded real test vanishes. -/
theorem centeredErrorPrefix_away_integral_tendsto (μ : Measure ℝ) [IsFiniteMeasure μ]
    (M : ℕ) (p κ : ℝ) (hp : 1 < p) (hκ : 0<κ)
    (ψ : ℝ → ℝ) (G : ℝ) (hG : 0 ≤ G) (hb : ∀ x, |ψ x|≤G)
    (hgap : ∀ᵐ x ∂μ, ∀ m < M, κ≤circleGap (((m:ℝ)+1)*x)) :
    Tendsto (fun n : ℕ => (n:ℝ)*∫ x, ψ x*|centeredErrorPrefix n M x|^p ∂μ) atTop (𝓝 0) := by
  let C : ℝ := G*(2/(Real.pi*κ))^p*μ.real Set.univ
  have hp0 : 0 < p := by linarith
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (g:=fun n : ℕ => C*(n:ℝ)^(1-p)) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have ht (x : ℝ) (hx : ∀ m < M, κ≤circleGap (((m:ℝ)+1)*x)) :
        ‖ψ x*|centeredErrorPrefix n M x|^p‖ ≤ G*(2/(Real.pi*κ*(n:ℝ)))^p := by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact mul_le_mul (hb x) (Real.rpow_le_rpow (abs_nonneg _) (centeredErrorPrefix_away_bound M n hn x κ hκ hx) hp0.le)
        (Real.rpow_nonneg (abs_nonneg _) _) hG
    have hI := norm_integral_le_of_norm_le_const (μ:=μ)
      (C:=G*(2/(Real.pi*κ*(n:ℝ)))^p) (hgap.mono ht)
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos hnR]
    refine (mul_le_mul_of_nonneg_left hI hnR.le).trans_eq ?_
    dsimp [C]
    rw [← div_div,Real.div_rpow (by positivity : 0 ≤ 2/(Real.pi*κ)) hnR.le,
      div_eq_mul_inv,← Real.rpow_neg hnR.le]
    have he : (n:ℝ)*(n:ℝ)^(-p) = (n:ℝ)^(1-p) := by
      rw [sub_eq_add_neg,Real.rpow_add hnR,Real.rpow_one]
    rw [← he]
    ring
  · rw [show (fun n : ℕ => C*(n:ℝ)^(1-p)) =
      (fun n : ℕ => C*(n:ℝ)^(-(p-1))) by funext n; congr 2; ring]
    have ht := (((tendsto_rpow_neg_atTop (by linarith : 0 < p-1)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C)
    simpa only [Function.comp_apply,mul_zero] using ht

/-- Conditional finite-window decomposition. The geometric assumptions on the finite
center list are explicit; no claim that this picks a particular rational partition. -/
theorem centeredErrorPrefix_finite_partition_tendsto (M : ℕ) (p δ c κ a b : ℝ)
    (hp : 1 < p) (hδ : 0<δ) (hc : 0 < c) (hκ : 0<κ) (hab : a ≤ b)
    (S : Finset ℝ)
    (hsep : ∀ r∈S, localWindowSeparation M r δ c)
    (hsub : ∀ r∈S, Set.Ioc (r-δ) (r+δ) ⊆ Set.Ioc a b)
    (hdisj : Set.PairwiseDisjoint (↑S : Set ℝ) (fun r => Set.Ioc (r-δ) (r+δ)))
    (houter : ∀ x∈Set.Ioc a b \ (⋃ r∈S, Set.Ioc (r-δ) (r+δ)),
      ∀ m < M, κ≤circleGap (((m:ℝ)+1)*x))
    (ψ : ℝ → ℝ) (hψ : Continuous ψ) (G : ℝ) (hG : 0 ≤ G)
    (hb : ∀ x, |ψ x|≤G)
    (hInt : ∀ n : ℕ, 2 ≤ n → IntegrableOn (fun x => ψ x*|centeredErrorPrefix n M x|^p) (Set.Ioc a b) volume) :
    Tendsto (fun n : ℕ => (n:ℝ)*(∫ x in a..b, ψ x*|centeredErrorPrefix n M x|^p)) atTop
      (𝓝 (∑ r∈S, ψ r*(∫ y, |centeredPrefixProfile M r y|^p))) := by
  let W (r : ℝ) := Set.Ioc (r-δ) (r+δ)
  let U := ⋃ r∈S, W r
  let D := Set.Ioc a b \ U
  let μ := volume.restrict D
  let f (n : ℕ) (x : ℝ) := ψ x*|centeredErrorPrefix n M x|^p
  have hU : MeasurableSet U := Finset.measurableSet_biUnion _ (fun r _ => measurableSet_Ioc)
  have hD : MeasurableSet D := measurableSet_Ioc.diff hU
  have hUsub : U ⊆ Set.Ioc a b := by
    intro x hx
    simp only [U,Set.mem_iUnion] at hx
    obtain ⟨r,hr,hx'⟩ := hx
    exact hsub r hr hx'
  have : IsFiniteMeasure μ := by
    have hfin : volume D < ⊤ := (measure_mono Set.sdiff_subset).trans_lt (by simp)
    exact ⟨by dsimp [μ]; simpa using hfin⟩
  have hgap : ∀ᵐ x ∂μ, ∀ m < M, κ≤circleGap (((m:ℝ)+1)*x) := by
    filter_upwards [ae_restrict_mem hD] with x hx
    exact houter x hx
  have houterLim := centeredErrorPrefix_away_integral_tendsto μ M p κ hp hκ ψ G hG hb hgap
  have hlocal (r : ℝ) (hr : r∈S) :=
    centeredErrorPrefix_local_scaled_integral_tendsto M p r δ c hp hδ hc (hsep r hr) ψ hψ G hG hb
  have hlocalSum := tendsto_finsetSum S hlocal
  have hlim := hlocalSum.add houterLim
  rw [add_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hsplit := integral_inter_add_sdiff hU (hInt n hn)
  rw [Set.inter_eq_self_of_subset_right hUsub] at hsplit
  have hsum := integral_biUnion_finset S (s:=W) (fun _ _ => measurableSet_Ioc) hdisj
    (fun r hr => (hInt n hn).mono_set (hsub r hr))
  change (∫ x in U, f n x) = _ at hsum
  change (∫ x in U, f n x)+(∫ x in D, f n x) = (∫ x in Set.Ioc a b, f n x) at hsplit
  rw [hsum] at hsplit
  rw [intervalIntegral.integral_of_le hab,← hsplit,mul_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  rw [intervalIntegral.integral_of_le (by linarith : r-δ≤r+δ)]
  
#print axioms centeredErrorPrefix_away_integral_tendsto
#print axioms centeredErrorPrefix_finite_partition_tendsto
end SineSquareTail
