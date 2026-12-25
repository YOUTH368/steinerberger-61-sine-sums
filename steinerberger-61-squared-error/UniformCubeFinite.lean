/- SPDX-License-Identifier: MIT -/
import UniformCubeFloor
import UniformCubeGrid
import NormalizedQuarticIntegerGrid
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace NormalizedQuarticBox
open SineResonance

theorem uniform_enclosed_floor (q N:Nat) (hq:q=2∨q=3)
    (S : Finset ℕ) (w : ℕ→ℝ) (B:Nat) (hB:400≤B)
    (a b:ℤ) (x:ℝ) (hmin:-2400≤a) (hab:a≤b) (hmax:b≤2400)
    (ha : (a:ℝ)/6≤x) (hb : x≤(b:ℝ)/6)
    (hw:∀k∈S,0≤w k) (hcontains:∀k:Nat,0<k→k≤16→k∈S)
    (hweight:∀k∈S,0<k→
      ((if q=2 then 582/1000 else 59/100):ℝ)*(4*(q:ℝ)^2)/(4*(q:ℝ)^2*(k:ℝ)^2-1)≤w k) :
    (uniformFloor q N a b:ℝ)/(den:ℝ)≤weightedBandKernel S w B x := by
  unfold uniformFloor
  split
  · have hM : maxAbsInt a b ≤ 2400 := by
      unfold maxAbsInt
      exact max_le (by omega) (by omega)
    have hx := (interval_abs_scaled a b 6 (by decide) x ha hb).2
    have hMR : (maxAbsInt a b:ℝ)≤2400 := by exact_mod_cast hM
    have hBR : (400:ℝ)≤B := by exact_mod_cast hB
    apply strongBand_interval_lower q hq S w B a b x ha hb _ hw hcontains hweight
    norm_num at hx
    linarith
  · simp only [Nat.cast_zero,zero_div]
    exact weightedBandKernel_nonneg S w B x hw

/-- Actual finite-box lower bound at every integer scaled frequency in range;
arbitrary ordered nonuniform intervals may be supplied, allowing alternative
compact certificate grids without changing the Fourier argument. -/
theorem uniform_finite_cubic_grid_lower (q N:Nat) (hq:q=2∨q=3)
    (s : Finset Nat) (a b : Nat→ℤ) (m:ℤ)
    (hmlo : -96≤m) (hmhi : m≤96)
    (hwidth : ∀i∈s,a i≤b i)
    (hbound : ∀i∈s,-1152≤a i ∧ b i≤1152)
    (horder : ∀i∈s,∀j∈s,i<j→b i≤a j)
    (S : Finset ℕ) (w : ℕ→ℝ)
    (hS0 : ∀k∈S,0<k) (hw : ∀k∈S,0≤w k)
    (hcontains : ∀k:Nat,0<k→k≤16→k∈S)
    (hweight:∀k∈S,0<k→
      ((if q=2 then 582/1000 else 59/100):ℝ)*(4*(q:ℝ)^2)/(4*(q:ℝ)^2*(k:ℝ)^2-1)≤w k) :
    (integerGridSum s a b (uniformFloor q N) m:ℝ)/((den:ℝ)^3*(6:ℝ)^2) ≤
      ∫ y,finiteResProfile S w y^3*Real.cos (2*Real.pi*((m:ℝ)/6)*y) := by
  apply ge_of_tendsto (weightedBandProduct_limit S w ((m:ℝ)/6) hS0)
  filter_upwards [eventually_ge_atTop (400:Nat)] with B hB
  let f := weightedBandKernel S w B
  have hG : Integrable (fun z : ℝ×ℝ=>f z.1*f z.2*f ((m:ℝ)/((6:Nat):ℝ)-z.1-z.2)) := by
    have hh := weightedBandProduct_integrable S w B ((m:ℝ)/6) hS0
    change Integrable (fun z : ℝ×ℝ=>weightedBandProduct S w B ((m:ℝ)/6) z) at hh
    simpa only [f,weightedBandProduct,Nat.cast_ofNat] using hh
  have hh := integerGrid_lower s a b (uniformFloor q N) m 6 f (by decide) hG
    (fun x=>weightedBandKernel_nonneg S w B x hw) hwidth horder ?_ ?_
  · simpa only [f,weightedBandProduct,Nat.cast_ofNat] using hh
  · intro i hi x hx
    have hb' := hbound i hi
    apply uniform_enclosed_floor q N hq S w B hB (a i) (b i) x (by omega) (hwidth i hi) (by omega) _ _ hw hcontains hweight
    · simpa only [Nat.cast_ofNat] using hx.1.le
    · simpa only [Nat.cast_ofNat] using hx.2
  · intro i hi j hj x hx
    have hi' := hbound i hi
    have hj' := hbound j hj
    have hwi := hwidth i hi
    have hwj := hwidth j hj
    apply uniform_enclosed_floor q N hq S w B hB (m-b i-b j) (m-a i-a j) x (by omega) (by omega) (by omega) _ _ hw hcontains hweight
    · simpa only [Nat.cast_ofNat] using hx.1
    · simpa only [Nat.cast_ofNat] using hx.2

end NormalizedQuarticBox

#print axioms NormalizedQuarticBox.uniform_finite_cubic_grid_lower
