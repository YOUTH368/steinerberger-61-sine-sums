/- SPDX-License-Identifier: MIT -/
import GeneralLpEnvelope
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option warningAsError true
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

theorem localLpEnvelope_ge_one (p y : ℝ) (hp : 1 < p) (hy : y ≠ 0) (hy1 : |y|≤1) :
    1 ≤ localLpEnvelope p y := by
  unfold localLpEnvelope
  rw [if_pos hy1]
  have hA : 1 ≤ (logSinRateConst+2*p)^p := Real.one_le_rpow (by linarith [logSinRateConst_nonneg]) (by linarith)
  have hB : 1 ≤ |y|^(-(1/2):ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (abs_pos.mpr hy) hy1 (by norm_num)
  nlinarith

theorem localLpEnvelope_antitone_abs (p a b : ℝ) (hp : 1 < p) (hb : b ≠ 0)
    (hab : |b|≤|a|) :
    localLpEnvelope p a ≤ localLpEnvelope p b := by
  have hb0 : 0 < |b| := abs_pos.mpr hb
  have ha0 : 0 < |a| := hb0.trans_le hab
  unfold localLpEnvelope
  by_cases hb1 : |b| ≤ 1
  · rw [if_pos hb1]
    by_cases ha1 : |a|≤1
    · rw [if_pos ha1]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hb0 hab (by norm_num))
        (Real.rpow_nonneg (by linarith [logSinRateConst_nonneg] : 0 ≤ logSinRateConst+2*p) _)
    · rw [if_neg ha1]
      have h : |a|^(-p) ≤ 1 := by
        have H := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 1) (le_of_not_ge ha1) (by linarith : -p ≤ 0)
        simpa using H
      exact h.trans (by simpa only [localLpEnvelope,if_pos hb1] using localLpEnvelope_ge_one p b hp hb hb1)
  · have ha1 : ¬|a|≤1 := fun h => hb1 (hab.trans h)
    rw [if_neg hb1,if_neg ha1]
    exact Real.rpow_le_rpow_of_nonpos hb0 hab (by linarith)

def modeResonant (m : ℕ) (r : ℝ) : Prop :=
  ((m:ℝ)+1)*r ∈ Set.range (Int.cast : ℤ → ℝ)

/-- Uniform mode bound inside a rescaled window, for resonant modes whose small
physical window lies in the half-cell and nonresonant modes separated from integers. -/
theorem dilated_mode_window_power_bound
    (m n : ℕ) (hn : 0 < n) (r δ c y p : ℝ) (hδ : 0<δ) (hc : 0 < c)
    (hp : 1 < p) (hy : y≠0) (hw : |y|≤(n:ℝ)*δ)
    (hsmall : ((m:ℝ)+1)*δ≤1/2)
    (hsep : ¬modeResonant m r → c ≤ circleGap (((m:ℝ)+1)*(r+y/(n:ℝ)))) :
    |cosTailError n (((m:ℝ)+1)*(r+y/(n:ℝ)))|^p ≤
      (1+(1/c)^p+(δ/c)^p)*localLpEnvelope p y := by
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hm : 0 < (m:ℝ)+1 := by positivity
  have hM : (1:ℝ) ≤ (m:ℝ)+1 := by exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  let B : ℝ := 1+(1/c)^p+(δ/c)^p
  have hB1 : 1 ≤ B := by dsimp [B]; linarith [Real.rpow_nonneg (by positivity : 0 ≤ 1/c) p,Real.rpow_nonneg (by positivity : 0 ≤ δ/c) p]
  have hB0 : 0 ≤ B := by linarith
  have henv := localLpEnvelope_nonneg p y (by linarith)
  classical
  by_cases hr : modeResonant m r
  · obtain ⟨k,hk⟩ := hr
    rw [show ((m:ℝ)+1)*(r+y/(n:ℝ)) = (((m:ℝ)+1)*y)/(n:ℝ)+(k:ℝ) by rw [hk]; ring,
      cosTailError_add_int]
    have hcell : |((m:ℝ)+1)*y|/(n:ℝ) ≤ 1/2 := by
      rw [abs_mul,abs_of_pos hm]
      calc
        _ ≤ (((m:ℝ)+1)*((n:ℝ)*δ))/(n:ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw hm.le) hnR.le
        _ = ((m:ℝ)+1)*δ := by field_simp
        _ ≤ _ := hsmall
    have h1 := cosTailError_scaled_power_bound n hn p (by linarith) (((m:ℝ)+1)*y)
      (mul_ne_zero hm.ne' hy) hcell
    have h2 : |y|≤|((m:ℝ)+1)*y| := by
      rw [abs_mul,abs_of_pos hm]
      exact le_mul_of_one_le_left (abs_nonneg _) hM
    refine h1.trans ((localLpEnvelope_antitone_abs p _ y hp hy h2).trans ?_)
    exact le_mul_of_one_le_left henv hB1
  · have hgap : 0 < circleGap (((m:ℝ)+1)*(r+y/(n:ℝ))) := hc.trans_le (hsep hr)
    have hfar := (cosHarmonic_logSin_two_regimes n hn _ hgap).1
    change |cosTailError n (((m:ℝ)+1)*(r+y/(n:ℝ)))|≤_ at hfar
    have hden : c*(n:ℝ) ≤ 2*circleGap (((m:ℝ)+1)*(r+y/(n:ℝ)))*((n+1:ℕ):ℝ) := by
      have hnn : (n:ℝ) ≤ ((n+1:ℕ):ℝ) := by push_cast; linarith
      calc
        _ ≤ circleGap (((m:ℝ)+1)*(r+y/(n:ℝ)))*(n:ℝ) :=
          mul_le_mul_of_nonneg_right (hsep hr) hnR.le
        _ ≤ (2*circleGap (((m:ℝ)+1)*(r+y/(n:ℝ))))*((n+1:ℕ):ℝ) :=
          mul_le_mul (by linarith) hnn hnR.le (by positivity)
    have hscalar : |cosTailError n (((m:ℝ)+1)*(r+y/(n:ℝ)))|≤(1/c)/(n:ℝ) := by
      refine hfar.trans ?_
      rw [div_div]
      exact one_div_le_one_div_of_le (by positivity) hden
    by_cases hy1 : |y|≤1
    · have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
      have hsmall' : (1/c)/(n:ℝ) ≤ 1/c := div_le_self (by positivity) hn1
      have hP := Real.rpow_le_rpow (abs_nonneg _) (hscalar.trans hsmall') (by linarith : 0 ≤ p)
      refine hP.trans ?_
      have hB : (1/c)^p ≤ B := by dsimp [B]; linarith [Real.rpow_nonneg (by positivity : 0 ≤ δ/c) p]
      exact hB.trans (le_mul_of_one_le_right hB0 (localLpEnvelope_ge_one p y hp hy hy1))
    · have hy0 : 0 < |y| := abs_pos.mpr hy
      have hd : (1/c)/(n:ℝ) ≤ (δ/c)/|y| := by
        apply (div_le_div_iff₀ hnR hy0).2
        calc
          _ ≤ (1/c)*((n:ℝ)*δ) := mul_le_mul_of_nonneg_left hw (by positivity)
          _ = _ := by ring
      have hP := Real.rpow_le_rpow (abs_nonneg _) (hscalar.trans hd) (by linarith : 0 ≤ p)
      rw [Real.div_rpow (by positivity : 0 ≤ δ/c) hy0.le] at hP
      have heq : (δ/c)^p / |y|^p = (δ/c)^p * |y|^(-p) := by rw [Real.rpow_neg hy0.le]; rfl
      rw [heq] at hP
      unfold localLpEnvelope
      rw [if_neg hy1]
      exact hP.trans (mul_le_mul_of_nonneg_right (by linarith [Real.rpow_nonneg (by positivity : 0 ≤ 1/c) p]) (Real.rpow_nonneg hy0.le _))


/-- Common nonresonant separation assumptions for all modes below M. -/
def localWindowSeparation (M : ℕ) (r δ c : ℝ) : Prop :=
  (∀ m < M, ((m:ℝ)+1)*δ ≤ 1/2) ∧
  (∀ m < M, ¬modeResonant m r → ∀ t : ℝ, |t| ≤ δ →
    c ≤ circleGap (((m:ℝ)+1)*(r+t)))

def localPrefixWindowConst (M : ℕ) (δ c p : ℝ) : ℝ :=
  (4/Real.pi)^p * ((M:ℝ)^(p-1) *
    ((∑ m ∈ Finset.range M, (sineWeight m)^p)*(1+(1/c)^p+(δ/c)^p)))

theorem localPrefixWindowConst_nonneg (M : ℕ) (δ c p : ℝ) (hδ : 0<δ) (hc : 0 < c) :
    0 ≤ localPrefixWindowConst M δ c p := by
  unfold localPrefixWindowConst
  have hS : 0 ≤ ∑ m ∈ Finset.range M, (sineWeight m)^p :=
    Finset.sum_nonneg fun m _ => Real.rpow_nonneg (sineWeight_nonneg m) _
  positivity

theorem centeredErrorPrefix_window_power_bound
    (M n : ℕ) (hn : 0 < n) (r δ c y p : ℝ)
    (hδ : 0<δ) (hc : 0 < c) (hp : 1 < p) (hy : y≠0)
    (hsep : localWindowSeparation M r δ c) (hw : |y|≤(n:ℝ)*δ) :
    |centeredErrorPrefix n M (r+y/(n:ℝ))|^p ≤
      localPrefixWindowConst M δ c p * localLpEnvelope p y := by
  let f : ℕ → ℝ := fun m => sineWeight m*cosTailError n (((m:ℝ)+1)*(r+y/(n:ℝ)))
  let B : ℝ := 1+(1/c)^p+(δ/c)^p
  have hp0 : 0 < p := by linarith
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht : |y/(n:ℝ)|≤δ := by
    rw [abs_div,abs_of_pos hnR]
    exact (div_le_iff₀ hnR).2 (by linarith)
  have hb (m : ℕ) (hm : m∈Finset.range M) :
      |f m|^p ≤ (sineWeight m)^p*(B*localLpEnvelope p y) := by
    dsimp only [f]
    rw [abs_mul,abs_of_nonneg (sineWeight_nonneg m),Real.mul_rpow (sineWeight_nonneg m) (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (dilated_mode_window_power_bound m n hn r δ c y p hδ hc hp hy hw
        (hsep.1 m (Finset.mem_range.mp hm))
        (fun hr => hsep.2 m (Finset.mem_range.mp hm) hr _ ht))
      (Real.rpow_nonneg (sineWeight_nonneg m) _)
  have hnorm : |∑ m ∈ Finset.range M, f m| ≤ ∑ m ∈ Finset.range M, |f m| := by
    simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.range M) f
  have hpow := Real.rpow_le_rpow (abs_nonneg _) hnorm hp0.le
  have hpow' := Real.rpow_sum_le_const_mul_sum_rpow (Finset.range M) f hp.le
  rw [Finset.card_range] at hpow'
  have hsum : (∑ m ∈ Finset.range M, |f m|^p) ≤
      (∑ m ∈ Finset.range M, (sineWeight m)^p)*(B*localLpEnvelope p y) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum hb
  have he : centeredErrorPrefix n M (r+y/(n:ℝ)) =
      -(4/Real.pi)*∑ m ∈ Finset.range M, f m := rfl
  rw [he,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 4/Real.pi),
    Real.mul_rpow (by positivity : 0 ≤ 4/Real.pi) (abs_nonneg _)]
  unfold localPrefixWindowConst
  calc
    _ ≤ (4/Real.pi)^p * ((∑ m ∈ Finset.range M, |f m|)^p) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ (4/Real.pi)^p * ((M:ℝ)^(p-1)*∑ m ∈ Finset.range M, |f m|^p) :=
      mul_le_mul_of_nonneg_left hpow' (by positivity)
    _ ≤ (4/Real.pi)^p * ((M:ℝ)^(p-1)*((∑ m ∈ Finset.range M, (sineWeight m)^p)*(B*localLpEnvelope p y))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) (by positivity)
    _ = _ := by dsimp only [B]; ring


def localRescaledWindow (n M : ℕ) (p r δ : ℝ) (ψ : ℝ → ℝ) (y : ℝ) : ℝ :=
  if |y| ≤ (n:ℝ)*δ then ψ (r+y/(n:ℝ))*|centeredErrorPrefix n M (r+y/(n:ℝ))|^p else 0

private theorem centeredErrorPrefix_measurable (n M : ℕ) :
    Measurable (centeredErrorPrefix n M) := by
  unfold centeredErrorPrefix cosTailError cosHarmonic
  fun_prop

theorem localRescaledWindow_measurable (n M : ℕ) (p r δ : ℝ)
    (ψ : ℝ → ℝ) (hψ : Measurable ψ) :
    Measurable (localRescaledWindow n M p r δ ψ) := by
  unfold localRescaledWindow
  have h : Measurable (centeredErrorPrefix n M) := centeredErrorPrefix_measurable n M
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) measurable_const

theorem localRescaledWindow_tendsto (M : ℕ) (p r δ : ℝ)
    (hδ : 0 < δ) (hp : 0 < p) (ψ : ℝ → ℝ) (hψ : ContinuousAt ψ r)
    (y : ℝ) (hy : y ≠ 0) :
    Tendsto (fun n : ℕ => localRescaledWindow n M p r δ ψ y) atTop
      (𝓝 (ψ r*|centeredPrefixProfile M r y|^p)) := by
  have ht := (tendsto_const_nhds (x:=y)).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht' : Tendsto (fun n : ℕ => r+y/(n:ℝ)) atTop (𝓝 r) := by
    simpa only [add_zero] using ht.const_add r
  have htest := hψ.tendsto.comp ht'
  have hpow := (Real.continuousAt_rpow_const (|centeredPrefixProfile M r y|) p (Or.inr hp.le)).tendsto.comp
    (centeredErrorPrefix_local_tendsto M r y hy).abs
  have hlim := htest.mul hpow
  apply hlim.congr'
  have hN := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hδ
  filter_upwards [tendsto_atTop.1 hN |y|] with n hn
  have hw : |y| ≤ (n:ℝ)*δ := by simpa only [mul_comm] using hn
  simp [localRescaledWindow,hw]

/-- Actual finite-mode local window weak mass, after rescaling x=r+y/n. Conditions
give a common positive nonresonant gap and a resonant half-cell. -/
theorem centeredErrorPrefix_local_window_integral_tendsto
    (M : ℕ) (p r δ c : ℝ) (hp : 1 < p) (hδ : 0 < δ) (hc : 0 < c)
    (hsep : localWindowSeparation M r δ c)
    (ψ : ℝ → ℝ) (hψ : Continuous ψ) (G : ℝ) (hG : 0 ≤ G)
    (hb : ∀ x, |ψ x| ≤ G) :
    Tendsto (fun n : ℕ => ∫ y, localRescaledWindow n M p r δ ψ y) atTop
      (𝓝 (∫ y, ψ r*|centeredPrefixProfile M r y|^p)) := by
  let B : ℝ := G*localPrefixWindowConst M δ c p
  have hB : 0 ≤ B := mul_nonneg hG (localPrefixWindowConst_nonneg M δ c p hδ hc)
  have hboundI : Integrable (fun y : ℝ => B*localLpEnvelope p y) :=
    (localLpEnvelope_integrable p hp).const_mul B
  apply tendsto_integral_filter_of_dominated_convergence (bound:=fun y => B*localLpEnvelope p y)
  · exact Eventually.of_forall fun n => (localRescaledWindow_measurable n M p r δ ψ hψ.measurable).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hz : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hz] with y hy
    unfold localRescaledWindow
    by_cases hw : |y| ≤ (n:ℝ)*δ
    · rw [if_pos hw,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      refine (mul_le_mul (hb _) (centeredErrorPrefix_window_power_bound M n hn r δ c y p hδ hc hp hy hsep hw)
        (Real.rpow_nonneg (abs_nonneg _) _) hG).trans_eq ?_
      dsimp [B]
      ring
    · rw [if_neg hw,norm_zero]
      exact mul_nonneg hB (localLpEnvelope_nonneg p y (by linarith))
  · exact hboundI
  · have hz : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hz] with y hy
    exact localRescaledWindow_tendsto M p r δ hδ (by linarith) ψ hψ.continuousAt y hy


theorem localRescaledWindow_integral_eq_scaled (M n : ℕ) (hn : 0 < n)
    (p r δ : ℝ) (hδ : 0≤δ) (ψ : ℝ → ℝ) :
    (∫ y, localRescaledWindow n M p r δ ψ y) =
      (n:ℝ)*(∫ x in r-δ..r+δ, ψ x*|centeredErrorPrefix n M x|^p) := by
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  let d := (n:ℝ)*δ
  have hd : 0 ≤ d := mul_nonneg hnR.le hδ
  let f : ℝ → ℝ := fun x => ψ x*|centeredErrorPrefix n M x|^p
  have he : localRescaledWindow n M p r δ ψ =
      (Set.Icc (-d) d).indicator (fun y => f (r+y/(n:ℝ))) := by
    funext y
    simp only [localRescaledWindow,Set.indicator,Set.mem_Icc,d,f,abs_le]
  rw [he,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -d ≤ d)]
  simp_rw [div_eq_mul_inv, mul_comm (_:ℝ) ((n:ℝ)⁻¹)]
  rw [intervalIntegral.integral_comp_add_mul f (inv_ne_zero hnR.ne') r]
  simp only [inv_inv,smul_eq_mul]
  have h1 : r+(n:ℝ)⁻¹*(-d)=r-δ := by dsimp [d]; field_simp; ring
  have h2 : r+(n:ℝ)⁻¹*d=r+δ := by dsimp [d]; field_simp
  rw [h1,h2]

theorem centeredErrorPrefix_local_scaled_integral_tendsto
    (M : ℕ) (p r δ c : ℝ) (hp : 1 < p) (hδ : 0 < δ) (hc : 0 < c)
    (hsep : localWindowSeparation M r δ c)
    (ψ : ℝ → ℝ) (hψ : Continuous ψ) (G : ℝ) (hG : 0 ≤ G)
    (hb : ∀ x, |ψ x| ≤ G) :
    Tendsto (fun n : ℕ => (n:ℝ)*(∫ x in r-δ..r+δ, ψ x*|centeredErrorPrefix n M x|^p)) atTop
      (𝓝 (ψ r*(∫ y, |centeredPrefixProfile M r y|^p))) := by
  rw [← integral_const_mul]
  apply (centeredErrorPrefix_local_window_integral_tendsto M p r δ c hp hδ hc hsep ψ hψ G hG hb).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  exact localRescaledWindow_integral_eq_scaled M n hn p r δ hδ.le ψ

#print axioms centeredErrorPrefix_local_scaled_integral_tendsto
#print axioms centeredErrorPrefix_local_window_integral_tendsto
#print axioms centeredErrorPrefix_window_power_bound
#print axioms localLpEnvelope_antitone_abs
#print axioms dilated_mode_window_power_bound
end SineSquareTail
