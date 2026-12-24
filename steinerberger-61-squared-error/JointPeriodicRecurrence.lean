/- SPDX-License-Identifier: MIT -/
import GenericProfiniteShadowing
set_option warningAsError true
noncomputable section
open Filter Set Finset
open scoped Topology BigOperators
namespace QuarticProfiniteTransfer

/-- A common coherent residue vector that approximates all coordinates
simultaneously produces a single recurrent arithmetic class for the
joint neighborhood (in sum distance), not separate classes. -/
theorem joint_recurrent_residue {ι : Type*} [Fintype ι]
    (F : ι → ℕ → ℝ) (Q : ℕ → ℕ) (c : ι → ℕ → ℕ → ℝ)
    (e : ι → ℕ → ℝ) (M₀ : ℕ) (L : ι → ℝ) (r : ℕ → ℕ)
    (hQ : ∀ M ≥ M₀, 0 < Q M)
    (hr : ∀ M ≥ M₀, r M < Q M)
    (he : ∀ i, Tendsto (e i) atTop (𝓝 0))
    (hcut : ∀ i M, M₀ ≤ M → ∀ η > 0, ∀ᶠ n in atTop, |F i n-c i M (n%Q M)|≤e i M+η)
    (hL : ∀ i M, M₀ ≤ M → |L i-c i M (r M)|≤e i M)
    (η : ℝ) (hη : 0<η) :
    ∃ M j : ℕ, 0 < Q M ∧ j < Q M ∧ ∀ᶠ n in atTop,
      n%Q M=j → (∑ i, |F i n-L i|)<η := by
  let δ := η/(4*((Fintype.card ι:ℝ)+1))
  have hδ : 0<δ := by unfold δ; positivity
  have hE : ∀ᶠ M in atTop,∀ i ∈ (Finset.univ:Finset ι), e i M<δ :=
    (eventually_all_finset Finset.univ).2 fun i _ => (he i).eventually_lt_const hδ
  obtain ⟨M,hm,hE'⟩ := ((eventually_ge_atTop M₀).and hE).exists
  refine ⟨M,r M,hQ M hm,hr M hm,?_⟩
  have hA : ∀ᶠ n in atTop,∀ i ∈ (Finset.univ:Finset ι), |F i n-c i M (n%Q M)|≤e i M+δ :=
    (eventually_all_finset Finset.univ).2 fun i _ => hcut i M hm δ hδ
  filter_upwards [hA] with n hn
  intro hres
  have hp (i : ι) : |F i n-L i|≤3*δ := by
    have htri := abs_sub_le (F i n) (c i M (r M)) (L i)
    have hh := hn i (mem_univ _)
    rw [hres] at hh
    rw [abs_sub_comm (c i M (r M)) (L i)] at htri
    linarith [hL i M hm,hE' i (mem_univ _)]
  calc
    _ ≤ ∑ _i : ι,3*δ := sum_le_sum fun i _=>hp i
    _ < η := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      unfold δ
      rw [← mul_assoc,←mul_div_assoc]
      apply (div_lt_iff₀ (by positivity : (0:ℝ)<4*((Fintype.card ι:ℝ)+1))).2
      nlinarith
#print axioms joint_recurrent_residue
end QuarticProfiniteTransfer
