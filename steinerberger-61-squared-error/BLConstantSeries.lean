/- SPDX-License-Identifier: MIT -/
import BLConstantFinite
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
set_option warningAsError true
noncomputable section
open Filter Topology Finset
open scoped Topology
namespace BLConstantSeries

theorem harmonic_double_difference :
    Tendsto (fun n : ℕ => (harmonic n:ℝ)-(harmonic (2*n):ℝ)) atTop (𝓝 (-Real.log 2)) := by
  have h2 : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
    apply tendsto_atTop_atTop.2
    intro b
    exact ⟨b, fun n hn => by omega⟩
  have h := Real.tendsto_harmonic_sub_log.sub (Real.tendsto_harmonic_sub_log.comp h2)
  have h' := h.sub_const (Real.log 2)
  have h'' : Tendsto (fun n : ℕ => ((harmonic n:ℝ)-Real.log n)-
      ((harmonic (2*n):ℝ)-Real.log (2*n:ℕ))-Real.log 2) atTop (𝓝 (-Real.log 2)) := by
    simpa only [sub_self,zero_sub,Function.comp_apply] using h'
  apply h''.congr'
  filter_upwards [eventually_ne_atTop (0:ℕ)] with n hn
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hnR]
  ring

theorem hasSum_term :
    HasSum term (3/2-2*Real.log 2) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg term_nonneg _).2
  have hdiv : Tendsto (fun n : ℕ => (2*(n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hm (n : ℕ) : (n:ℝ) ≤ (2:ℝ)*(n:ℝ)+1 := by
      have hn : 0 ≤ (n:ℝ) := by positivity
      linarith only [hn]
    exact tendsto_atTop_mono hm hcast
  have hmain := (harmonic_double_difference.const_mul 2).add_const (3/2:ℝ)
  have hsq : Tendsto (fun n : ℕ => (2*(n:ℝ)+1)⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using hdiv.pow 2
  have h := (hmain.sub hdiv).sub (hsq.const_mul (1/2:ℝ))
  have h' : Tendsto (fun n : ℕ => 2*((harmonic n:ℝ)-(harmonic (2*n):ℝ))+3/2-
       (2*(n:ℝ)+1)⁻¹-(1/2)*(2*(n:ℝ)+1)⁻¹^2) atTop (𝓝 (3/2-2*Real.log 2)) := by
    convert h using 1; ring
  apply h'.congr'
  filter_upwards [] with n
  rw [partial_sum_term]
  have hn : (2*(n:ℝ)+1) ≠ 0 := by positivity
  field_simp [hn]

#print axioms partial_sum_term
#print axioms harmonic_double_difference
#print axioms hasSum_term
end BLConstantSeries
