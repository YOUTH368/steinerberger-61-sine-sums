/- SPDX-License-Identifier: MIT -/
import QuarticWeightedMajorant
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter Finset
open scoped Topology Interval
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

def quartetLimitTest (a : Fin 4→ℕ) (ψ : ℝ→ℝ) : ℝ :=
  ∑ r∈quartetCommonRoots a,ψ r*(∫ y,∏ i,quartetProfile (a i) y)

def quartetFiniteTest (n : ℕ) (a : Fin 4→ℕ) (ψ : ℝ→ℝ) : ℝ :=
  (n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*(∏ i,cosTailError n ((a i:ℝ)*x)))

theorem quartetGlobalMajorant_nonneg (a : Fin 4→ℕ) (ha : ∀ i,0<a i) :
    0≤quartetGlobalMajorant a := by
  unfold quartetGlobalMajorant
  exact add_nonneg (quartetPairMajorant_nonneg a ha) (mul_nonneg quartetLocalConst_nonneg (by positivity))

theorem quartetFinite_test_error_bound (n : ℕ) (hn : 2≤n) (a : Fin 4→ℕ) (ha : ∀i,0<a i)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (hper : Function.Periodic ψ 1) (hb : ∀x,|ψ x|≤1)
    (hl : ∀x y,|ψ x-ψ y|≤|x-y|) :
    |quartetFiniteTest n a ψ-quartetLimitTest a ψ|≤quartetGlobalMajorant a/(n:ℝ) := by
  have h := quartetGlobalError_bound n hn a ha ψ hψ hper hb hl
  change |(n:ℝ)*(quartetFiniteTest n a ψ-quartetLimitTest a ψ)|≤quartetGlobalMajorant a at h
  have hnR : 0<(n:ℝ) := by positivity
  rw [abs_mul,abs_of_pos hnR,mul_comm] at h
  exact (le_div_iff₀ hnR).2 h

/-- Exact leading weak atom formula for every actual ordered quartet.
No finite-prefix LP limit assumption is needed. -/
theorem quartetFiniteTest_tendsto (a : Fin 4→ℕ) (ha : ∀i,0<a i)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (hper : Function.Periodic ψ 1) (hb : ∀x,|ψ x|≤1)
    (hl : ∀x y,|ψ x-ψ y|≤|x-y|) :
    Tendsto (fun n=>quartetFiniteTest n a ψ) atTop (𝓝 (quartetLimitTest a ψ)) := by
  have hD : Tendsto (fun n : ℕ=>quartetFiniteTest n a ψ-quartetLimitTest a ψ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (g:=fun n : ℕ=>quartetGlobalMajorant a/(n:ℝ)) (Eventually.of_forall fun _=>norm_nonneg _)
    · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
      rw [Real.norm_eq_abs]
      exact quartetFinite_test_error_bound n hn a ha ψ hψ hper hb hl
    · have h := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (quartetGlobalMajorant a)
      simpa only [mul_zero,Function.comp_apply,div_eq_mul_inv] using h
  have hh := hD.add (tendsto_const_nhds (x:=quartetLimitTest a ψ))
  simpa only [zero_add,sub_add_cancel] using hh

#print axioms quartetFinite_test_error_bound
#print axioms quartetFiniteTest_tendsto
end SineSquareTail
