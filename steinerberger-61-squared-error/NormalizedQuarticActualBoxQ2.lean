/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticActualBoxQ3
set_option warningAsError true
set_option maxHeartbeats 500000
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace NormalizedQuarticBox
open SineResonance

attribute [local irreducible] q2GridSum integerGridSum lower

theorem q2_box_threshold :
    (1/10:ℝ)<(q2GridSum:ℝ)/((den:ℝ)^3*(2:ℝ)^2) := by
  rw [q2GridSum_exact]
  norm_num [den]

theorem q2_band_raw_lower (S : Finset ℕ) (w : ℕ→ℝ) (B : ℕ) (hB : 130≤B)
    (hS0 : ∀k∈S,0 < k)
    (hw : ∀k∈S,0≤w k)
    (hcontains : ∀k : ℕ,0 < k→k≤130→k∈S)
    (hweight : ∀k∈S,0 < k→(56/100:ℝ)/(k:ℝ)^2≤w k) :
    (integerGridSum (Finset.range 32) q2Left q2Right (lower 2 56 100) 1:ℝ)/
      ((den:ℝ)^3*(2:ℝ)^2) ≤
      ∫ z,weightedBandProduct S w B (1/2) z := by
  let f := weightedBandKernel S w B
  have hG : Integrable (fun z : ℝ×ℝ=>f z.1*f z.2*f (((1:ℤ):ℝ)/((2:ℕ):ℝ)-z.1-z.2)) := by
    have hh := weightedBandProduct_integrable S w B (1/2) hS0
    change Integrable (fun z : ℝ×ℝ=>weightedBandProduct S w B (1/2) z) at hh
    simpa only [f,weightedBandProduct,Int.cast_one,Nat.cast_ofNat] using hh
  have hh := integerGrid_lower (Finset.range 32) q2Left q2Right (lower 2 56 100)
    (1:ℤ) (2:ℕ) f (by decide) hG
    (fun x=>weightedBandKernel_nonneg S w B x hw)
    (fun i _=>by unfold q2Right q2Left;omega)
    (fun i _ j _ hij=>by unfold q2Right q2Left;omega) ?_ ?_
  · simpa only [f,weightedBandProduct,Int.cast_one,Nat.cast_ofNat] using hh
  · intro i hi x hx
    have hi' := Finset.mem_range.1 hi
    apply q2_enclosed_floor S w B hB (q2Left i) (q2Right i) x _ _ _ ?_ ?_ hw hcontains hweight
    · unfold q2Left;omega
    · unfold q2Right q2Left;omega
    · unfold q2Right q2Left;omega
    · simpa only [Nat.cast_ofNat] using hx.1.le
    · simpa only [Nat.cast_ofNat] using hx.2
  · intro i hi j hj x hx
    have hi' := Finset.mem_range.1 hi
    have hj' := Finset.mem_range.1 hj
    apply q2_enclosed_floor S w B hB (1-q2Right i-q2Right j) (1-q2Left i-q2Left j) x _ _ _ ?_ ?_ hw hcontains hweight
    · unfold q2Right q2Left;omega
    · unfold q2Right q2Left;omega
    · unfold q2Left;omega
    · simpa only [Nat.cast_ofNat] using hx.1
    · simpa only [Nat.cast_ofNat] using hx.2

theorem q2_band_grid_lower (S : Finset ℕ) (w : ℕ→ℝ) (B : ℕ) (hB : 130≤B)
    (hS0 : ∀k∈S,0 < k) (hw : ∀k∈S,0≤w k)
    (hcontains : ∀k : ℕ,0 < k→k≤130→k∈S)
    (hweight : ∀k∈S,0 < k→(56/100:ℝ)/(k:ℝ)^2≤w k) :
    (q2GridSum:ℝ)/((den:ℝ)^3*(2:ℝ)^2) ≤
      ∫ z,weightedBandProduct S w B (1/2) z := by
  rw [←q2_box_sum_eq]
  exact q2_band_raw_lower S w B hB hS0 hw hcontains hweight

theorem actual_finite_q2_cubic_lower (S : Finset ℕ) (w : ℕ→ℝ)
    (hS0 : ∀k∈S,0 < k)
    (hw : ∀k∈S,0≤w k)
    (hcontains : ∀k : ℕ,0 < k→k≤130→k∈S)
    (hweight : ∀k∈S,0 < k→(56/100:ℝ)/(k:ℝ)^2≤w k) :
    (1/10:ℝ)<∫ y,finiteResProfile S w y^3*Real.cos (2*Real.pi*(1/2)*y) := by
  apply q2_box_threshold.trans_le
  apply ge_of_tendsto (weightedBandProduct_limit S w (1/2) hS0)
  filter_upwards [eventually_ge_atTop (130:ℕ)] with B hB
  exact q2_band_grid_lower S w B hB hS0 hw hcontains hweight

#print axioms q2_box_threshold
#print axioms q2_band_grid_lower
#print axioms actual_finite_q2_cubic_lower
end NormalizedQuarticBox
