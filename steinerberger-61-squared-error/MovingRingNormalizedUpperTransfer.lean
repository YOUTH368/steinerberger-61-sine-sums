/- SPDX-License-Identifier: MIT -/
import MovingRingActualProbabilityMeasures
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter
namespace SineMovingRing

theorem normalizedAtomTest_abs_bound (p : ℝ) (hp : 1<p) (ψ : ℝ→ℝ)
    (G : ℝ) (hb : ∀ x,|ψ x|≤G) : |normalizedAtomTest p ψ|≤G := by
  let μ := atomPowerProbability p
  let : IsProbabilityMeasure μ := atomPowerProbability_isProbability p hp
  rw [←atomPowerProbability_integral p hp ψ]
  have h := norm_integral_le_of_norm_le_const (μ:=μ) (f:=ψ) (C:=G)
    (Eventually.of_forall fun x=>by simpa only [Real.norm_eq_abs] using hb x)
  have hm : μ.real univ=1 := by rw [measureReal_def,measure_univ,ENNReal.toReal_one]
  simpa only [Real.norm_eq_abs,hm,mul_one] using h

/-- Transfer an actual full raw Lipschitz weak-test O(1/n) rate to the
genuine normalized actual probability measures. The sole remaining input is
the raw rate with explicit constant. No assumed mass convergence is needed. -/
theorem normalizedPowerMeasure_upper_of_raw (p : ℝ) (hp : 1<p)
    (C : ℝ) (hC : 0<C)
    (hRaw : ∀ n : ℕ, 2≤n → ∀ ψ : ℝ→ℝ, Measurable ψ → Function.Periodic ψ 1 →
      ∀ G L : ℝ, 0≤G → 0≤L → (∀ x,|ψ x|≤G) →
        (∀ x y,|ψ x-ψ y|≤L*|x-y|) →
      |actualFiniteTest n p ψ-actualAtomTest p ψ|≤C*(G+L)/(n:ℝ)) :
    ∃ B : ℝ, 0<B ∧ ∃ N : ℕ, ∀ n≥N, ∀ ψ : ℝ→ℝ, Measurable ψ →
      Function.Periodic ψ 1 → ∀ G L : ℝ, 0≤G → 0≤L →
      (∀ x,|ψ x|≤G) → (∀ x y,|ψ x-ψ y|≤L*|x-y|) →
      |(∫ x,ψ x ∂finitePowerProbability n p)-(∫ x,ψ x ∂atomPowerProbability p)|
        ≤B*(G+L)/(n:ℝ) := by
  let M := actualAtomMass p
  have hM : 0<M := (actualAtomMass_pos_finite p hp).2
  obtain ⟨N,hN⟩ := exists_nat_ge (max 2 (2*C/M))
  refine ⟨4*C/M,by positivity,N,?_⟩
  intro n hn ψ hψ hper G L hG hL hb hLip
  have hnR : (N:ℝ)≤n := by exact_mod_cast hn
  have h2 : (2:ℝ)≤n := (le_max_left _ _).trans (hN.trans hnR)
  have hn2 : 2≤n := by exact_mod_cast h2
  have hn0 : 0<(n:ℝ) := by positivity
  have hcut : 2*C/M≤(n:ℝ) := (le_max_right _ _).trans (hN.trans hnR)
  let m := actualFiniteMass n p
  let F := actualFiniteTest n p ψ
  let A := actualAtomTest p ψ
  have hm : 0 < m := actualFiniteMass_pos p hp n hn2
  have hMass : |m-M|≤C/(n:ℝ) := by
    have hh := hRaw n hn2 (fun _=>1) measurable_const (by intro; rfl)
      1 0 (by norm_num) (by norm_num) (by intro;norm_num) (by intro;norm_num)
    simpa only [m,M,actualFiniteMass,actualAtomMass,add_zero,mul_one] using hh
  have hcut' : C/(n:ℝ)≤M/2 := (div_le_iff₀ hn0).2 (by
    have hh := (div_le_iff₀ hM).1 hcut
    nlinarith)
  have hmLower : M/2 ≤ m := by linarith [neg_le_abs (m-M),hMass.trans hcut']
  have hFirst : |F-A|≤C*(G+L)/(n:ℝ) := hRaw n hn2 ψ hψ hper G L hG hL hb hLip
  have hA : |A/M|≤G := normalizedAtomTest_abs_bound p hp ψ G hb
  rw [finitePowerProbability_integral n hn2 p hp ψ,atomPowerProbability_integral p hp ψ]
  change |F/m-A/M|≤_
  have he : F/m-A/M=(F-A)/m+(A/M)*((M-m)/m) := by
    field_simp [hm.ne',hM.ne']
    ring
  rw [he]
  calc
    _≤|(F-A)/m|+|(A/M)*((M-m)/m)| := abs_add_le _ _
    _=|F-A|/m+|A/M| * (|M-m|/m) := by
      simp only [abs_div,abs_mul,abs_of_pos hm]
    _≤(C*(G+L)/(n:ℝ))/m+G*((C/(n:ℝ))/m) := by
      rw [abs_sub_comm M m]
      exact add_le_add (div_le_div_of_nonneg_right hFirst hm.le)
        (mul_le_mul hA (div_le_div_of_nonneg_right hMass hm.le) (by positivity) hG)
    _≤(C*(G+L)/(n:ℝ))/(M/2)+G*((C/(n:ℝ))/(M/2)) := by
      exact add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity) hmLower)
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hmLower) hG)
    _=(2*C/M)*(G+L)/(n:ℝ)+(2*C/M)*G/(n:ℝ) := by ring
    _=((2*C/M)/(n:ℝ))*(G+L)+((2*C/M)/(n:ℝ))*G := by ring
    _≤((2*C/M)/(n:ℝ))*(G+L)+((2*C/M)/(n:ℝ))*(G+L) := by
      have hGL : G≤G+L := le_add_of_nonneg_right hL
      have hcoef : 0≤(2*C/M)/(n:ℝ) := by positivity
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hGL hcoef)
    _=(4*C/M)*(G+L)/(n:ℝ) := by ring

#print axioms normalizedAtomTest_abs_bound
#print axioms normalizedPowerMeasure_upper_of_raw
end SineMovingRing
