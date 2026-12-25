/- SPDX-License-Identifier: MIT -/
import LargePowerWeightScaling
set_option warningAsError true
set_option maxHeartbeats 300000
noncomputable section
open Filter Finset MeasureTheory
open scoped BigOperators
namespace SineLargePower
open NormalizedQuarticGap

/-- For powers n≥25, improve the aggregate denominator tail by dominating
all reciprocal ratios by their fiftieth powers; the weight scale is still
the exact full W_k^n. -/
theorem large_power_aggregate_tail (b : ℕ→ℝ) (n k N:ℕ)
    (hn:25≤n) (hk:0<k) (hkN:k≤N) (C:ℝ) (hC:0≤C)
    (hb0:∀q≥N,0≤b q)
    (hb:∀q≥N,b q≤C*(qWeightMass q)^n/(q:ℝ)) :
    Summable (fun i:ℕ=>(Nat.totient (i+N):ℝ)*b (i+N)) ∧
    (∑' i:ℕ,(Nat.totient (i+N):ℝ)*b (i+N))≤
      C*(qWeightMass k)^n * ((k:ℝ)^50*(1/(N:ℝ)^50+1/(49*(N:ℝ)^49))) := by
  let V := C*(qWeightMass k)^n*(k:ℝ)^50
  have hV : 0≤V := by have := qWeightMass_pos k hk; unfold V; positivity
  have hcontrol : ∀ i:ℕ,(Nat.totient (i+N):ℝ)*b (i+N)≤V*(1/((i+N:ℕ):ℝ)^50) := by
    intro i
    let q := i+N
    have hq : N≤q := by omega
    have hq0 : 0<q := (hk.trans_le hkN).trans_le hq
    have hkq : k≤q := hkN.trans hq
    have hqR : (0:ℝ)<q := by exact_mod_cast hq0
    have hkqR : (k:ℝ)≤q := by exact_mod_cast hkq
    have hratio0 : 0≤(k:ℝ)/q := by positivity
    have hratio1 : (k:ℝ)/q≤1 := (div_le_one hqR).2 hkqR
    have hφ : (Nat.totient q:ℝ)≤q := by exact_mod_cast Nat.totient_le q
    have hpow := pow_le_pow_left₀ (qWeightMass_pos q hq0).le (qWeightMass_scaled_le k q hk hkq) n
    rw [mul_pow,←pow_mul] at hpow
    have hrpow := contraction_pow_le hratio0 hratio1 (show 50≤2*n by omega)
    change (Nat.totient q:ℝ)*b q≤V*(1/(q:ℝ)^50)
    calc
      _≤(q:ℝ)*(C*(qWeightMass q)^n/(q:ℝ)) := mul_le_mul hφ (hb q hq) (hb0 q hq) hqR.le
      _=C*(qWeightMass q)^n := by field_simp
      _≤C*(((k:ℝ)/q)^(2*n)*(qWeightMass k)^n) := mul_le_mul_of_nonneg_left hpow hC
      _≤C*(((k:ℝ)/q)^50*(qWeightMass k)^n) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hrpow (pow_nonneg (qWeightMass_pos k hk).le n)) hC
      _=_ := by unfold V; rw [div_pow]; ring
  have hs := (reciprocalPower_tail_summable N 50 (by decide)).mul_left V
  have hsum := hs.of_nonneg_of_le
    (fun i=>mul_nonneg (by positivity) (hb0 (i+N) (by omega))) hcontrol
  have hl := hsum.tsum_le_tsum hcontrol hs
  rw [tsum_mul_left] at hl
  refine ⟨hsum,hl.trans ?_⟩
  have hbound := reciprocalPower_tail_bound N 50 (hk.trans_le hkN) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.reduceSub] at hbound
  calc
    _≤V*(1/(N:ℝ)^50+1/(49*(N:ℝ)^49)) := mul_le_mul_of_nonneg_left hbound hV
    _=_ := by unfold V; ring

#print axioms large_power_aggregate_tail
end SineLargePower
