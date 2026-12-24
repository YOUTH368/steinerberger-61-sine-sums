/- SPDX-License-Identifier: MIT -/
import MovingRingNormalizedUpperTransfer
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace SineMovingRing

/-- Transfer an actual full raw Lipschitz weak-test rate E(n)→0 to the
genuine normalized actual probability measures. The sole remaining input is
the raw rate with explicit constant. No assumed mass convergence is needed. -/
theorem normalizedPowerMeasure_upper_of_rate (p : ℝ) (hp : 1<p)
    (C : ℝ) (hC : 0<C) (E : ℕ→ℝ) (hE : ∀ n,0≤E n)
    (ht : Tendsto E atTop (𝓝 0))
    (hRaw : ∀ n : ℕ, 2≤n → ∀ ψ : ℝ→ℝ, Measurable ψ → Function.Periodic ψ 1 →
      ∀ G L : ℝ, 0≤G → 0≤L → (∀ x,|ψ x|≤G) →
        (∀ x y,|ψ x-ψ y|≤L*|x-y|) →
      |actualFiniteTest n p ψ-actualAtomTest p ψ|≤C*(G+L)*E n) :
    ∃ B : ℝ, 0<B ∧ ∃ N : ℕ, ∀ n≥N, ∀ ψ : ℝ→ℝ, Measurable ψ →
      Function.Periodic ψ 1 → ∀ G L : ℝ, 0≤G → 0≤L →
      (∀ x,|ψ x|≤G) → (∀ x y,|ψ x-ψ y|≤L*|x-y|) →
      |(∫ x,ψ x ∂finitePowerProbability n p)-(∫ x,ψ x ∂atomPowerProbability p)|
        ≤B*(G+L)*E n := by
  let M := actualAtomMass p
  have hM : 0<M := (actualAtomMass_pos_finite p hp).2
  have hh : ∀ᶠ n : ℕ in atTop, E n<M/(2*C) :=
    (tendsto_order.1 ht).2 _ (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hh
  refine ⟨4*C/M,by positivity,N+2,?_⟩
  intro n hn ψ hψ hper G L hG hL hb hLip
  have hnN : N≤n := by omega
  have hn2 : 2≤n := by omega
  have hEn : 0≤E n := hE n
  have hcut := hN n hnN
  let m := actualFiniteMass n p
  let F := actualFiniteTest n p ψ
  let A := actualAtomTest p ψ
  have hm : 0 < m := actualFiniteMass_pos p hp n hn2
  have hMass : |m-M|≤C*E n := by
    have hh := hRaw n hn2 (fun _=>1) measurable_const (by intro; rfl)
      1 0 (by norm_num) (by norm_num) (by intro;norm_num) (by intro;norm_num)
    simpa only [m,M,actualFiniteMass,actualAtomMass,add_zero,mul_one] using hh
  have hcut' : C*E n≤M/2 := by
    have hh := (lt_div_iff₀ (by positivity : 0<2*C)).1 hcut
    nlinarith
  have hmLower : M/2 ≤ m := by linarith [neg_le_abs (m-M),hMass.trans hcut']
  have hFirst : |F-A|≤C*(G+L)*E n := hRaw n hn2 ψ hψ hper G L hG hL hb hLip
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
    _≤(C*(G+L)*E n)/m+G*((C*E n)/m) := by
      rw [abs_sub_comm M m]
      exact add_le_add (div_le_div_of_nonneg_right hFirst hm.le)
        (mul_le_mul hA (div_le_div_of_nonneg_right hMass hm.le) (by positivity) hG)
    _≤(C*(G+L)*E n)/(M/2)+G*((C*E n)/(M/2)) := by
      exact add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity) hmLower)
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hmLower) hG)
    _=(2*C/M)*(G+L)*E n+(2*C/M)*G*E n := by ring
    _=((2*C/M)*E n)*(G+L)+((2*C/M)*E n)*G := by ring
    _≤((2*C/M)*E n)*(G+L)+((2*C/M)*E n)*(G+L) := by
      have hGL : G≤G+L := le_add_of_nonneg_right hL
      have hcoef : 0≤(2*C/M)*E n := by positivity
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hGL hcoef)
    _=(4*C/M)*(G+L)*E n := by ring

#print axioms normalizedPowerMeasure_upper_of_rate
end SineMovingRing
