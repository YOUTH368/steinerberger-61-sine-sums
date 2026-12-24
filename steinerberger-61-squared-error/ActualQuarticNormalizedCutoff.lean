/- SPDX-License-Identifier: MIT -/
import ActualQuarticNormalizedBounds
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter Finset
open scoped Topology
namespace SineSquareTail
open SineMovingRing SineGeneralP
def quarticOne : ℝ→ℝ := fun _=>1
theorem quarticOne_cont : Continuous quarticOne := continuous_const
theorem quarticOne_per : Function.Periodic quarticOne 1 := fun _=>rfl
theorem quarticOne_bound : ∀x,|quarticOne x|≤1 := by intro x; simp [quarticOne]
theorem quarticOne_lip : ∀x y,|quarticOne x-quarticOne y|≤|x-y| := by intro x y; simp [quarticOne]
def quarticRawC : ℝ := ∑' m,quarticActualCoeff m*quarticActualMajorant m
def quarticAtomB : ℝ := ∑' m,quarticActualCoeff m*quarticAtomMajorant m
def quarticH (M : ℕ) : ℝ := quarticMajorantTail quarticActualMajorant M+quarticMajorantTail quarticAtomMajorant M
theorem quarticH_tendsto : Tendsto quarticH atTop (𝓝 0) := by
  unfold quarticH
  simpa only [add_zero] using actualQuartic_full_scaled_cutoff_tail_tendsto.add
    (quarticMajorantTail_tendsto quarticAtomMajorant quarticAtomMajorant_summable)
theorem quarticFullAtomMass_pos : 0<actualQuarticAtomTest quarticOne :=
  (actualAtomMass_pos_finite 4 (by norm_num)).2
theorem quarticH_bounds (M : ℕ) :
    0≤quarticMajorantTail quarticActualMajorant M ∧ 0≤quarticMajorantTail quarticAtomMajorant M := by
  constructor
  · apply tsum_nonneg
    intro m
    split
    · exact le_rfl
    · exact mul_nonneg (quarticActualCoeff_nonneg m)
        ((abs_nonneg _).trans (quartetActualScaledDiff_bound 2 (by norm_num) m quarticOne quarticOne_cont quarticOne_per quarticOne_bound quarticOne_lip))
  · apply tsum_nonneg
    intro m
    split
    · exact le_rfl
    · exact mul_nonneg (quarticActualCoeff_nonneg m)
        ((abs_nonneg _).trans (quarticAtomMajorant_bound m quarticOne quarticOne_bound))
theorem quartic_density_mass_gap (n : ℕ) (hn : 2≤n) :
    |actualQuarticDensityTest n quarticOne-actualQuarticAtomTest quarticOne|≤quarticRawC/(n:ℝ) := by
  have H := quartic_full_scaled_uniform_bound n hn quarticOne quarticOne_cont quarticOne_per quarticOne_bound quarticOne_lip
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  unfold quarticActualScaledDiff at H
  rw [abs_mul,abs_of_pos hn0,mul_comm] at H
  exact (le_div_iff₀ hn0).2 H
theorem quartic_prefix_mass_gap (n M : ℕ) (hn : 2≤n) :
    |actualQuarticPrefixDensityTest n M quarticOne-actualQuarticPrefixAtomTest M quarticOne|≤quarticRawC/(n:ℝ) := by
  have H := quartic_prefix_scaled_uniform_bound n M hn quarticOne quarticOne_cont quarticOne_per quarticOne_bound quarticOne_lip
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  unfold quarticPrefixScaledDiff at H
  rw [abs_mul,abs_of_pos hn0,mul_comm] at H
  exact (le_div_iff₀ hn0).2 H
theorem quartic_density_cutoff_mass (n M : ℕ) (hn : 2≤n) :
    |actualQuarticDensityTest n quarticOne-actualQuarticPrefixDensityTest n M quarticOne|≤quarticH M := by
  have H := actualQuartic_full_scaled_cutoff n M hn quarticOne quarticOne_cont quarticOne_per quarticOne_bound quarticOne_lip
  have hA := quartic_atom_cutoff M quarticOne quarticOne_cont quarticOne_per quarticOne_bound quarticOne_lip
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  unfold quarticActualScaledDiff quarticPrefixScaledDiff at H
  rw [←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)] at H
  have h := (le_mul_of_one_le_left (abs_nonneg _) hn1).trans H
  have he : actualQuarticDensityTest n quarticOne-actualQuarticPrefixDensityTest n M quarticOne =
      (actualQuarticDensityTest n quarticOne-actualQuarticAtomTest quarticOne-
       (actualQuarticPrefixDensityTest n M quarticOne-actualQuarticPrefixAtomTest M quarticOne))+
       (actualQuarticAtomTest quarticOne-actualQuarticPrefixAtomTest M quarticOne) := by ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add h hA)
def quarticNormalizedScaled (n : ℕ) (ψ : ℝ→ℝ) : ℝ :=
    (n:ℝ)*(actualQuarticDensityTest n ψ/actualQuarticDensityTest n quarticOne-
      actualQuarticAtomTest ψ/actualQuarticAtomTest quarticOne)
def quarticNormalizedPrefixScaled (n M : ℕ) (ψ : ℝ→ℝ) : ℝ :=
    (n:ℝ)*(actualQuarticPrefixDensityTest n M ψ/actualQuarticPrefixDensityTest n M quarticOne-
      actualQuarticPrefixAtomTest M ψ/actualQuarticPrefixAtomTest M quarticOne)
theorem quartic_normalized_identity (n : ℕ) (ψ : ℝ→ℝ)
    (ha : actualQuarticDensityTest n quarticOne≠0)
    (hb : actualQuarticAtomTest quarticOne≠0) :
    quarticNormalizedScaled n ψ =
      (quarticActualScaledDiff n ψ-actualQuarticAtomTest ψ*quarticActualScaledDiff n quarticOne/actualQuarticAtomTest quarticOne)/
      actualQuarticDensityTest n quarticOne := by
  unfold quarticNormalizedScaled quarticActualScaledDiff
  field_simp
  ring
theorem quartic_normalized_prefix_identity (n M : ℕ) (ψ : ℝ→ℝ)
    (ha : actualQuarticPrefixDensityTest n M quarticOne≠0)
    (hb : actualQuarticPrefixAtomTest M quarticOne≠0) :
    quarticNormalizedPrefixScaled n M ψ =
      (quarticPrefixScaledDiff n M ψ-actualQuarticPrefixAtomTest M ψ*quarticPrefixScaledDiff n M quarticOne/actualQuarticPrefixAtomTest M quarticOne)/
      actualQuarticPrefixDensityTest n M quarticOne := by
  unfold quarticNormalizedPrefixScaled quarticPrefixScaledDiff
  field_simp
  ring
theorem quarticNormalized_uniform_cutoff :
    ∃ K : ℝ,∃ N M₀ : ℕ,∀ n≥N,∀ M≥M₀,∀ ψ : ℝ→ℝ,
    Continuous ψ→Function.Periodic ψ 1→(∀x,|ψ x|≤1)→(∀x y,|ψ x-ψ y|≤|x-y|)→
    |quarticNormalizedScaled n ψ-quarticNormalizedPrefixScaled n M ψ|≤K*quarticH M := by
  let δ := actualQuarticAtomTest quarticOne/4
  have hδ : 0<δ := by unfold δ; linarith [quarticFullAtomMass_pos]
  have ht : Tendsto (fun n : ℕ=>quarticRawC/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually_lt_const hδ)
  obtain ⟨M₀,hM⟩ := eventually_atTop.1 (quarticH_tendsto.eventually_lt_const hδ)
  let C := quarticRawC
  let B := quarticAtomB
  let K := (1+(C+B)/δ+B*C/δ^2)/δ+(C+B*C/δ)/δ^2
  refine ⟨K,max N 2,M₀,?_⟩
  intro n hn M hm ψ hc hper hG hL
  have hn2 : 2≤n := le_trans (le_max_right _ _) hn
  have hnN : N≤n := le_trans (le_max_left _ _) hn
  have hnm := hN n hnN
  have hmm := hM M hm
  have htails := quarticH_bounds M
  have hg : quarticMajorantTail quarticActualMajorant M≤quarticH M := by unfold quarticH; linarith [htails.2]
  have hg' : quarticMajorantTail quarticAtomMajorant M≤quarticH M := by unfold quarticH; linarith [htails.1]
  have hA := quartic_density_mass_gap n hn2
  have hA' := quartic_prefix_mass_gap n M hn2
  have hB := quartic_atom_cutoff M quarticOne quarticOne_cont quarticOne_per quarticOne_bound quarticOne_lip
  have hD := quartic_density_cutoff_mass n M hn2
  have hδeq : 4*δ=actualQuarticAtomTest quarticOne := by unfold δ; ring
  have ha : δ≤actualQuarticDensityTest n quarticOne := by linarith [(abs_le.mp hA).1]
  have hb : δ≤actualQuarticAtomTest quarticOne := by linarith
  have hb' : δ≤actualQuarticPrefixAtomTest M quarticOne := by linarith [(abs_le.mp hB).2]
  have ha' : δ≤actualQuarticPrefixDensityTest n M quarticOne := by linarith [(abs_le.mp hB).2,(abs_le.mp hA').1]
  rw [quartic_normalized_identity n ψ (hδ.trans_le ha).ne' (hδ.trans_le hb).ne',
    quartic_normalized_prefix_identity n M ψ (hδ.trans_le ha').ne' (hδ.trans_le hb').ne']
  have h := normalized_scaled_diff_perturbation
    (quarticActualScaledDiff n ψ) (quarticPrefixScaledDiff n M ψ)
    (quarticActualScaledDiff n quarticOne) (quarticPrefixScaledDiff n M quarticOne)
    (actualQuarticAtomTest ψ) (actualQuarticPrefixAtomTest M ψ)
    (actualQuarticDensityTest n quarticOne) (actualQuarticPrefixDensityTest n M quarticOne)
    (actualQuarticAtomTest quarticOne) (actualQuarticPrefixAtomTest M quarticOne)
    δ C B (quarticH M) hδ ha ha' hb hb'
    (quartic_prefix_scaled_uniform_bound n M hn2 ψ hc hper hG hL)
    (quartic_full_scaled_uniform_bound n hn2 quarticOne quarticOne_cont quarticOne_per quarticOne_bound quarticOne_lip)
    (quartic_prefix_scaled_uniform_bound n M hn2 quarticOne quarticOne_cont quarticOne_per quarticOne_bound quarticOne_lip)
    (quartic_prefix_atom_uniform_bound M ψ hc hper hG hL)
    ((actualQuartic_full_scaled_cutoff n M hn2 ψ hc hper hG hL).trans hg)
    ((actualQuartic_full_scaled_cutoff n M hn2 quarticOne quarticOne_cont quarticOne_per quarticOne_bound quarticOne_lip).trans hg)
    ((quartic_atom_cutoff M ψ hc hper hG hL).trans hg') hD (hB.trans hg')
  refine h.trans_eq ?_
  unfold K
  ring
#print axioms quarticNormalized_uniform_cutoff
end SineSquareTail
