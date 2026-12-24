/- SPDX-License-Identifier: MIT -/
import ActualFiniteProfileFourierPositive
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace SineResonance

def weightedBandKernel (S : Finset ℕ) (w : ℕ→ℝ) (B : ℕ) (x : ℝ) : ℝ :=
  ∑ k∈S,w k*bandKernel k B x

def weightedBandProduct (S : Finset ℕ) (w : ℕ→ℝ) (B : ℕ) (ξ : ℝ) (z : ℝ×ℝ) : ℝ :=
  weightedBandKernel S w B z.1 * weightedBandKernel S w B z.2 *
    weightedBandKernel S w B (ξ-z.1-z.2)

def weightedBandTerm (w : ℕ→ℝ) (B i j k : ℕ) (ξ : ℝ) (z : ℝ×ℝ) : ℝ :=
  (w i*w j*w k)*mixedBandIntegrand i j k B ξ z

theorem weightedBandKernel_nonneg (S : Finset ℕ) (w : ℕ→ℝ) (B : ℕ) (x : ℝ)
    (hw : ∀k∈S,0 ≤ w k) : 0 ≤ weightedBandKernel S w B x :=
  sum_nonneg fun k hk=>mul_nonneg (hw k hk) (bandKernel_nonneg _ _ _)

theorem weightedBandProduct_expand (S : Finset ℕ) (w : ℕ→ℝ) (B : ℕ) (ξ : ℝ) (z : ℝ×ℝ) :
    weightedBandProduct S w B ξ z =
      ∑ i∈S,∑ j∈S,∑ k∈S,weightedBandTerm w B i j k ξ z := by
  unfold weightedBandProduct weightedBandKernel
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  unfold weightedBandTerm mixedBandIntegrand
  ring

theorem weightedBandTerm_integrable (w : ℕ→ℝ) (B i j k : ℕ) (ξ : ℝ)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
    Integrable (weightedBandTerm w B i j k ξ) :=
  (mixedBand_integrable i j k B ξ (by exact_mod_cast hi) (by exact_mod_cast hj) (by exact_mod_cast hk)).const_mul _

theorem weightedBandProduct_integrable (S : Finset ℕ) (w : ℕ→ℝ) (B : ℕ) (ξ : ℝ)
    (hS : ∀m∈S,0 < m) : Integrable (weightedBandProduct S w B ξ) := by
  have h := integrable_finsetSum S (fun i hi=>integrable_finsetSum S (fun j hj=>integrable_finsetSum S
    (fun k hk=>weightedBandTerm_integrable w B i j k ξ (hS i hi) (hS j hj) (hS k hk))))
  exact h.congr (Filter.Eventually.of_forall (fun z=> (weightedBandProduct_expand S w B ξ z).symm))

theorem weightedBandProduct_integral_eq (S : Finset ℕ) (w : ℕ→ℝ) (B : ℕ) (ξ : ℝ)
    (hS : ∀m∈S,0 < m) :
    (∫ z,weightedBandProduct S w B ξ z) =
      ∑ i∈S,∑ j∈S,∑ k∈S,(w i*w j*w k)*mixedBandTriple i j k B ξ := by
  simp_rw [weightedBandProduct_expand]
  rw [integral_finsetSum S (fun i hi=>integrable_finsetSum S (fun j hj=>integrable_finsetSum S
    (fun k hk=>weightedBandTerm_integrable w B i j k ξ (hS i hi) (hS j hj) (hS k hk))))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum S (fun j hj=>integrable_finsetSum S
    (fun k hk=>weightedBandTerm_integrable w B i j k ξ (hS i hi) (hS j hj) (hS k hk)))]
  apply Finset.sum_congr rfl
  intro j hj
  rw [integral_finsetSum S (fun k hk=>weightedBandTerm_integrable w B i j k ξ (hS i hi) (hS j hj) (hS k hk))]
  apply Finset.sum_congr rfl
  intro k hk
  unfold weightedBandTerm mixedBandTriple
  rw [integral_const_mul]

/-- Exact band-to-actual finite weighted cubic limit. This identifies the
positive two-dimensional box convolution integral with the actual
finite resonant profile cosine cubic, by the earlier mixed-band inversion. -/
theorem weightedBandProduct_limit (S : Finset ℕ) (w : ℕ→ℝ) (ξ : ℝ)
    (hS : ∀m∈S,0 < m) :
    Tendsto (fun B : ℕ=>∫ z,weightedBandProduct S w B ξ z) atTop
      (𝓝 (∫ y,finiteResProfile S w y^3*Real.cos (2*Real.pi*ξ*y))) := by
  rw [finiteResProfile_fourier_cube_eq S w hS ξ]
  simp_rw [weightedBandProduct_integral_eq S w _ ξ hS]
  apply tendsto_finsetSum
  intro i hi
  apply tendsto_finsetSum
  intro j hj
  apply tendsto_finsetSum
  intro k hk
  have h := mixed_profile_integral_tendsto i j k (hS i hi) (hS j hj) (hS k hk) id tendsto_id ξ
  have h' : Tendsto (fun B : ℕ=>mixedBandTriple i j k B ξ) atTop
      (𝓝 (∫ y,positiveProfile i y*positiveProfile j y*positiveProfile k y*Real.cos (2*Real.pi*ξ*y))) := by
    apply h.congr'
    filter_upwards [eventually_ge_atTop i,eventually_ge_atTop j,eventually_ge_atTop k]
      with B hBi hBj hBk
    exact mixed_finite_band_inverse i j k B (hS i hi) (hS j hj) (hS k hk) hBi hBj hBk ξ
  simpa only [mixedWeightedTerm,integral_const_mul] using h'.const_mul (w i*w j*w k)

#print axioms weightedBandProduct_integrable
#print axioms weightedBandProduct_integral_eq
#print axioms weightedBandProduct_limit
end SineResonance
