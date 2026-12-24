/- SPDX-License-Identifier: MIT -/
import PeriodicallyApproximatedCesaro
import Mathlib.Analysis.SpecificLimits.Basic
set_option warningAsError true
noncomputable section
open Filter Set Finset
open scoped Topology BigOperators
namespace QuarticProfiniteTransfer
/-- Eventual uniform approximation by convergent real sequences along a common
subsequence proves convergence by completeness, not just nonconvergence of
the original sequence. -/
theorem cesaro_limit_of_cutoffs
    (F : ℕ→ℝ) (G : ℕ→ℕ→ℝ) (ε c : ℕ→ℝ) (p : ℕ→ℕ)
    (hp : Tendsto p atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (hcut : ∀ᶠ M in atTop, ∀ᶠ n in atTop, |F n-G M n|≤ε M)
    (hc : ∀ᶠ M in atTop,Tendsto (fun k=>G M (p k)) atTop (𝓝 (c M))) :
    ∃ L : ℝ, Tendsto (fun k=>F (p k)) atTop (𝓝 L) ∧
      ∀ᶠ M in atTop, |L-c M|≤ε M := by
  have hCauchy : CauchySeq (fun k=>F (p k)) := by
    apply Metric.cauchySeq_iff.mpr
    intro η hη
    obtain ⟨M,hMε,hMcut,hMc⟩ := ((hε.eventually_lt_const (by positivity : 0<η/5)).and (hcut.and hc)).exists
    have h1 := hp.eventually hMcut
    have h2 := (Metric.tendsto_nhds.mp hMc) (η/5) (by positivity)
    have h := h1.and h2
    obtain ⟨N,hN⟩ := eventually_atTop.mp h
    refine ⟨N,?_⟩
    intro m hm n hn
    obtain ⟨hFm,hGm⟩ := hN m hm
    obtain ⟨hFn,hGn⟩ := hN n hn
    simp only [Real.dist_eq,abs_lt] at hGm hGn ⊢
    obtain ⟨hm1,hm2⟩ := abs_le.mp hFm
    obtain ⟨hn1,hn2⟩ := abs_le.mp hFn
    constructor <;> linarith
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨L,hL,?_⟩
  filter_upwards [hcut,hc] with M hM hcM
  exact le_of_tendsto ((hL.sub hcM).abs) (hp.eventually hM)

/-- A sequence approximable by periodic residue arrays with vanishing
eventual error admits limiting averages of every fixed real Lipschitz
test. The limit is approximated by the finite residue averages with the
same cutoff multiplied by the test's Lipschitz constant. No probability
normalization, convergence of the original sequence, or injectivity of
its residue representation is hypothesized. -/
theorem cesaro_tests_of_periodic_approx (F : ℕ→ℝ) (Q : ℕ→ℕ)
    (c : ℕ→ℕ→ℝ) (e : ℕ→ℝ) (M₀ : ℕ)
    (hQ : ∀ M≥M₀,0<Q M)
    (he : Tendsto e atTop (𝓝 0))
    (hcut : ∀ M≥M₀,∀ η>0,∀ᶠ n in atTop,|F n-c M (n%Q M)|≤e M+η)
    (test : ℝ→ℝ) (K : ℝ) (hK : 0≤K)
    (hLip : ∀ x y, |test x-test y|≤K*|x-y|) :
    ∃ L : ℝ, Tendsto (meanSequence (fun n=>test (F n))) atTop (𝓝 L) ∧
      ∀ M≥M₀, |L-meanSequence (fun j=>test (c M j)) (Q M)|≤K*e M := by
  let A := meanSequence (fun n=>test (F n))
  let B (M : ℕ) := meanSequence (fun n=>test (c M (n%Q M)))
  let C (M : ℕ) := meanSequence (fun j=>test (c M j)) (Q M)
  have hc (M : ℕ) (hm : M₀≤M) : Tendsto (B M) atTop (𝓝 (C M)) :=
    periodic_mean_tendsto (Q M) (hQ M hm) (fun j=>test (c M j))
  have hdiff (M : ℕ) (hm : M₀≤M) (η : ℝ) (hη : 0<η) :
      ∀ᶠ n in atTop, |A n-B M n|≤K*e M+η := by
    apply mean_eventual_approx _ _ _ _ _ hη
    intro z hz
    have hδ : 0<z/(K+1) := div_pos hz (by linarith)
    filter_upwards [hcut M hm _ hδ] with n hn
    apply (hLip _ _).trans
    have hmul := mul_le_mul_of_nonneg_left hn hK
    have hsmall : K*(z/(K+1))≤z := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (show 0<K+1 by linarith)).2
      nlinarith
    linarith
  let E (M : ℕ) := K*e M+((M:ℝ)+1)⁻¹
  have hinv : Tendsto (fun M:ℕ=>((M:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa only [mul_zero,zero_add] using (he.const_mul K).add hinv
  have hcut' : ∀ᶠ M in atTop,∀ᶠ n in atTop, |A n-B M n|≤E M :=
    (eventually_ge_atTop M₀).mono fun M hm => hdiff M hm _ (by positivity)
  have hc' : ∀ᶠ M in atTop,Tendsto (fun n=>B M (id n)) atTop (𝓝 (C M)) :=
    (eventually_ge_atTop M₀).mono fun M hm=>hc M hm
  obtain ⟨L,hL,_⟩ := cesaro_limit_of_cutoffs A B E C id tendsto_id hE hcut' hc'
  refine ⟨L,hL,?_⟩
  intro M hm
  change |L-C M|≤K*e M
  by_contra hn
  have hpos : 0<(|L-C M|-K*e M)/2 := by linarith
  have hbound := le_of_tendsto ((hL.sub (hc M hm)).abs) (hdiff M hm _ hpos)
  linarith

#print axioms cesaro_tests_of_periodic_approx
end QuarticProfiniteTransfer

