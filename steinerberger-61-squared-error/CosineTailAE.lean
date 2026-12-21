/- SPDX-License-Identifier: MIT -/
import CosineTailMixed
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

set_option warningAsError true
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace

namespace SineSquareTail

def tailPartial (a n N : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (1 / ((k:ℝ)+n+1)) * wave (↑(a*(k+n+1))) x

theorem cosineTerm_coe (a n k : ℕ) :
    (cosineTerm a n k : ℝ → ℝ) =ᵐ[unitMeasure]
      fun x => (1 / ((k:ℝ)+n+1)) * wave (↑(a*(k+n+1))) x := by
  unfold cosineTerm
  have h := (wave_memLp (↑(a*(k+n+1)))).coeFn_toLp
  filter_upwards [Lp.coeFn_smul (1 / ((k:ℝ)+n+1)) (waveL2 ↑(a*(k+n+1))), h] with x h₁ h₂
  change _ = _ at h₁
  rw [h₁]
  change (1 / ((k:ℝ)+n+1)) * waveL2 ↑(a*(k+n+1)) x = _
  exact congrArg (fun z : ℝ => (1 / ((k:ℝ)+n+1)) * z) h₂

theorem partial_coe (a n N : ℕ) :
    ((∑ k ∈ Finset.range N, cosineTerm a n k : UnitL2) : ℝ → ℝ)
       =ᵐ[unitMeasure] tailPartial a n N := by
  have h := ae_all_iff.2 (fun k => cosineTerm_coe a n k)
  filter_upwards [Lp.coeFn_finsetSum (Finset.range N) (cosineTerm a n), h] with x h₁ h₂
  rw [h₁, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => h₂ k

/-- A scalar a.e. limit of the true cosine tail partial sums identifies their
Hilbert-space sum up to an a.e. equality. No pointwise Fourier claim is assumed. -/
theorem ae_cosineTail_of_pointwise {a : ℕ} (ha : 0 < a) (n : ℕ) (g : ℝ → ℝ)
    (hg : ∀ᵐ x ∂unitMeasure, Tendsto (fun N => tailPartial a n N x) atTop (𝓝 (g x))) :
    (cosineTail a n : ℝ → ℝ) =ᵐ[unitMeasure] g := by
  let F (N : ℕ) : UnitL2 := ∑ k ∈ Finset.range N, cosineTerm a n k
  have hF : Tendsto F atTop (𝓝 (cosineTail a n)) :=
    (summable_shifted_dilated ha n).hasSum.tendsto_sum_nat
  obtain ⟨seq, hseq, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  have hpart := ae_all_iff.2 (fun N => partial_coe a n N)
  filter_upwards [hg, hlim, hpart] with x h1 h2 h3
  apply tendsto_nhds_unique h2
  exact (h1.comp hseq.tendsto_atTop).congr (fun N => (h3 (seq N)).symm)

#print axioms ae_cosineTail_of_pointwise
end SineSquareTail
