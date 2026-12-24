/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticTailRational
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
namespace NormalizedQuarticGap

/-- The weighted first moment has q^-2 rather than q^-1 scaling.
Therefore the totient-weighted q ≥ 4 majorant decays with exponent nine. -/
theorem denominatorFirst_tail_bound (b : ℕ→ℝ)
    (hb0 : ∀ q ≥ 4,0 ≤ b q)
    (hb : ∀ q ≥ 4,b q ≤ (1/5)*(qWeightMass q)^4/(q:ℝ)^2) :
    Summable (fun k : ℕ=>(Nat.totient (k+4):ℝ)*b (k+4)) ∧
      denominatorAggregate b 4 ≤ (1/5)*(267/500:ℝ)^4*(1/(4:ℝ)^9+1/(8*(4:ℝ)^8)) := by
  let C : ℝ := 1/5
  let W : ℝ := 267/500
  have hcontrol : ∀ k : ℕ,(Nat.totient (k+4):ℝ)*b (k+4) ≤ C*W^4*(1/((k+4:ℕ):ℝ)^9) := by
    intro k
    let q := k+4
    have hq : 4 ≤ q := by omega
    have hq0 : 0 < q := by omega
    have hqR : (0:ℝ) < q := by exact_mod_cast hq0
    have hφ : (Nat.totient q:ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
    have hpow := pow_le_pow_left₀ (qWeightMass_pos q hq0).le (qWeightMass_tail_bound4 q hq) 4
    change (Nat.totient q:ℝ)*b q ≤ _
    calc
      _ ≤ (q:ℝ)*(C*(qWeightMass q)^4/(q:ℝ)^2) := mul_le_mul hφ (hb q hq) (hb0 q hq) hqR.le
      _=C*(qWeightMass q)^4/(q:ℝ) := by field_simp
      _ ≤ C*(W/(q:ℝ)^2)^4/(q:ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num [C])) hqR.le
      _=_ := by
        change _=C*W^4*(1/(q:ℝ)^9)
        field_simp
  have hs := (reciprocalPower_tail_summable 4 9 (by decide)).mul_left (C*W^4)
  have hsum := hs.of_nonneg_of_le
    (fun k=>mul_nonneg (Nat.cast_nonneg _) (hb0 (k+4) (by omega))) hcontrol
  have hle := hsum.tsum_le_tsum hcontrol hs
  rw [tsum_mul_left] at hle
  refine ⟨hsum,hle.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity [C,W])
  have hbound := reciprocalPower_tail_bound 4 9 (by decide) (by decide)
  norm_num at hbound ⊢
  exact hbound

/-- Uniform exact weighted first-moment off-origin denominator cap,
conditional only on the sharp scalar weighted fourth moment ≤ 1/5. -/
theorem denominatorFirst_off_bound (b : ℕ→ℝ)
    (hb0 : ∀q ≥ 2,0 ≤ b q)
    (hb : ∀q ≥ 2,b q ≤ (1/5)*(qWeightMass q)^4/(q:ℝ)^2) :
    Summable (fun k : ℕ=>(Nat.totient (k+2):ℝ)*b (k+2)) ∧
      denominatorAggregate b 2 ≤ 1/50000 := by
  have htail := denominatorFirst_tail_bound b
    (fun q hq=>hb0 q (by omega)) (fun q hq=>hb q (by omega))
  have hs : Summable (fun k : ℕ=>(Nat.totient (k+2):ℝ)*b (k+2)) := by
    apply (summable_nat_add_iff 2).1
    simpa only [show ∀ k : ℕ,k+2+2=k+4 from fun k=>by omega] using htail.1
  have h2 : b 2 ≤ (1/5)*(137/1000:ℝ)^4/2^2 := by
    have hpow := pow_le_pow_left₀ (qWeightMass_pos 2 (by decide)).le W2_bounds.2.le 4
    exact (hb 2 (by decide)).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by norm_num))
  have h3 : b 3 ≤ (1/5)*(3/50:ℝ)^4/3^2 := by
    have hpow := pow_le_pow_left₀ (qWeightMass_pos 3 (by decide)).le W3_bounds.2.le 4
    exact (hb 3 (by decide)).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by norm_num))
  refine ⟨hs,?_⟩
  unfold denominatorAggregate
  rw [←hs.sum_add_tsum_nat_add 2]
  have hh : (∑' k : ℕ,(Nat.totient (k+2+2):ℝ)*b (k+2+2)) = denominatorAggregate b 4 := by
    unfold denominatorAggregate
    apply tsum_congr
    intro k
    rw [show k+2+2=k+4 by omega]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.reduceAdd]
  have hφ2 : Nat.totient 2=1 := by decide
  have hφ3 : Nat.totient 3=2 := by decide
  rw [hφ2,hφ3]
  push_cast
  rw [hh]
  linarith [htail.2]

#print axioms denominatorFirst_tail_bound
#print axioms denominatorFirst_off_bound
end NormalizedQuarticGap
