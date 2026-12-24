/- SPDX-License-Identifier: MIT -/
import GenericCesaroCutoffs
set_option warningAsError true
noncomputable section
open Filter Set Finset
open scoped Topology BigOperators
namespace QuarticProfiniteTransfer

/-- Joint limiting empirical statistics for finitely many real sequences
with a common periodic residue approximation, including correlations
between the coordinates. The test is Lipschitz in the sum of their distances. -/
theorem joint_cesaro_tests_of_periodic_approx {ι : Type*} [Fintype ι]
    (F : ι → ℕ → ℝ) (Q : ℕ → ℕ)
    (c : ι → ℕ → ℕ → ℝ) (e : ι → ℕ → ℝ) (M₀ : ℕ)
    (hQ : ∀ M ≥ M₀, 0 < Q M)
    (he : ∀ i, Tendsto (e i) atTop (𝓝 0))
    (hcut : ∀ i M, M₀ ≤ M → ∀ η > 0, ∀ᶠ n in atTop,
      |F i n-c i M (n%Q M)|≤e i M+η)
    (test : (ι → ℝ) → ℝ) (K : ℝ) (hK : 0≤K)
    (hLip : ∀ x y, |test x-test y|≤K*∑ i, |x i-y i|) :
    ∃ L : ℝ, Tendsto (meanSequence (fun n=>test (fun i=>F i n))) atTop (𝓝 L) ∧
      ∀ M ≥ M₀, |L-meanSequence (fun j=>test (fun i=>c i M j)) (Q M)|≤K*∑ i,e i M := by
  let E (M : ℕ) := K*∑ i,e i M
  have hE : Tendsto E atTop (𝓝 0) := by
    have h : Tendsto (fun M=>∑ i,e i M) atTop (𝓝 (∑ _i : ι,(0:ℝ))) :=
      tendsto_finsetSum _ fun i _ => he i
    simpa only [Finset.sum_const_zero,mul_zero] using h.const_mul K
  let A (n : ℕ) := test (fun i=>F i n)
  let B (M j : ℕ) := test (fun i=>c i M j)
  have hcut' : ∀ M ≥ M₀,∀ η > 0,∀ᶠ n in atTop, |A n-B M (n%Q M)|≤E M+η := by
    intro M hm η hη
    let D := K*(Fintype.card ι:ℝ)+1
    have hD : 0<D := by unfold D; positivity
    have hδ : 0<η/D := div_pos hη hD
    have hAll : ∀ᶠ n in atTop,∀ i ∈ (Finset.univ : Finset ι),
        |F i n-c i M (n%Q M)|≤e i M+η/D := by
      exact (eventually_all_finset Finset.univ).2 fun i _=>hcut i M hm (η/D) hδ
    filter_upwards [hAll] with n hn
    have hsum := Finset.sum_le_sum hn
    have hh := mul_le_mul_of_nonneg_left hsum hK
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
    have hsmall : K*((Fintype.card ι:ℝ)*(η/D))≤η := by
      rw [←mul_assoc,←mul_div_assoc]
      apply (div_le_iff₀ hD).2
      unfold D
      nlinarith
    have hl := hLip (fun i=>F i n) (fun i=>c i M (n%Q M))
    change |A n-B M (n%Q M)|≤E M+η
    unfold E
    linarith
  obtain ⟨L,hL,hb⟩ := cesaro_tests_of_periodic_approx A Q B E M₀ hQ hE hcut'
    id 1 zero_le_one (fun x y=>by simp)
  refine ⟨L,hL,?_⟩
  intro M hm
  simpa only [id_eq,one_mul,E,A,B] using hb M hm

#print axioms joint_cesaro_tests_of_periodic_approx
end QuarticProfiniteTransfer
