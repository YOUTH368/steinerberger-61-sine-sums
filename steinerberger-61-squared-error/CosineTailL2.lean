/- SPDX-License-Identifier: MIT -/
import CosineTailFinite
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.PSeries

set_option warningAsError true
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace

namespace SineSquareTail

def unitMeasure : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

local instance : IsFiniteMeasure unitMeasure := by
  unfold unitMeasure
  infer_instance

abbrev UnitL2 := Lp ℝ 2 unitMeasure

theorem wave_memLp (m : ℤ) : MemLp (wave m) 2 unitMeasure :=
  MemLp.of_bound (wave_continuous m).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by simpa only [wave, Real.norm_eq_abs] using Real.abs_cos_le_one _)

def waveL2 (m : ℤ) : UnitL2 := (wave_memLp m).toLp (wave m)

theorem inner_waveL2 {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    ⟪waveL2 a, waveL2 b⟫_ℝ = if a = b then 1/2 else 0 := by
  rw [L2.inner_def]
  have hf (m : ℤ) : (waveL2 m : ℝ → ℝ) =ᵐ[unitMeasure] wave m := (wave_memLp m).coeFn_toLp
  calc
    _ = ∫ x, wave a x * wave b x ∂unitMeasure := by
      apply integral_congr_ae
      filter_upwards [hf a, hf b] with x hx hy
      simp [hx, hy, mul_comm]
    _ = ∫ x in (0:ℝ)..1, wave a x * wave b x := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      rfl
    _ = _ := integral_wave_mul_of_pos ha hb

theorem orthonormal_shifted_dilated {a : ℕ} (ha : 0 < a) (n : ℕ) :
    Orthonormal ℝ (fun k : ℕ => Real.sqrt 2 • waveL2 (↑(a*(k+n+1)))) := by
  rw [orthonormal_iff_ite]
  intro i j
  have hi : (0 : ℤ) < ↑(a*(i+n+1)) := by exact_mod_cast Nat.mul_pos ha (by omega)
  have hj : (0 : ℤ) < ↑(a*(j+n+1)) := by exact_mod_cast Nat.mul_pos ha (by omega)
  have h := inner_waveL2 hi hj
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, h, Int.natCast_inj]
  by_cases he : i = j
  · subst j
    simp only [if_true]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  · have hne : a*(i+n+1) ≠ a*(j+n+1) := by
      intro hh
      have hc := Nat.eq_of_mul_eq_mul_left ha hh
      omega
    simp [he, hne]

/-- The positive shifted and dilated cosine tail really sums in L² on [0,1].
This constructs a Hilbert-space limit, without identifying its a.e. representative
with a particular external Fourier expansion. -/
theorem summable_shifted_dilated {a : ℕ} (ha : 0 < a) (n : ℕ) :
    Summable (fun k : ℕ => (1 / ((k : ℝ) + n + 1)) • waveL2 (↑(a*(k+n+1)))) := by
  let v (k : ℕ) := Real.sqrt 2 • waveL2 (↑(a*(k+n+1)))
  have hv : Orthonormal ℝ v := orthonormal_shifted_dilated ha n
  let c (k : ℕ) := 1 / ((k : ℝ) + n + 1) / Real.sqrt 2
  have hd : Summable (fun k : ℕ => 1 / ((k : ℝ) + n + 1)^2) := by
    have hh := ((Real.summable_one_div_nat_pow (p := 2)).2 (by decide)).comp_injective
      (fun i j h => Nat.add_right_cancel (m := n+1) h : Function.Injective (fun i => i+(n+1)))
    change Summable (fun k : ℕ => 1 / (↑(k+(n+1)) : ℝ)^2) at hh
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hh
  have hc : Summable (fun k : ℕ => ‖c k‖^2) := by
    simpa only [Real.norm_eq_abs, sq_abs, c, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] using hd.div_const 2
  have hV := (hv.orthogonalFamily.summable_iff_norm_sq_summable c).2 hc
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos_of_pos (by norm_num)
  refine hV.congr fun k => ?_
  change c k • v k = _
  dsimp [v,c]
  rw [smul_smul, div_mul_cancel₀ _ hs.ne']

#print axioms summable_shifted_dilated
end SineSquareTail
