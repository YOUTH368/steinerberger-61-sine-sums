/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
set_option warningAsError true
noncomputable section
namespace SineSquareTail

/-- Exponents chosen to balance the two leading elementary cutoff errors. -/
def weakRateBeta (p : ℝ) : ℝ := (p-1)/(5*p+4)
def weakRateAlpha (p : ℝ) : ℝ := 3/(5*p+4)
def weakRateModeCutoff (n : ℕ) (p : ℝ) : ℕ := ⌊(n:ℝ)^(weakRateBeta p)⌋₊
def weakRateRadiusCutoff (n : ℕ) (p : ℝ) : ℝ := (n:ℝ)^(weakRateAlpha p)

theorem weakRate_exponent_arithmetic (p : ℝ) (hp : 1<p) :
    let β := weakRateBeta p
    let α := weakRateAlpha p
    0<β ∧ 0<α ∧ α+2*β≤2/5 ∧ β≤1/5 ∧
      4*β+3*α-1= -β ∧ 2*β+α*(1-p)= -β ∧
      2*p*β+1-p≤ -β ∧ 2*β+α-1≤ -β := by
  dsimp [weakRateBeta,weakRateAlpha]
  have hd : 0<5*p+4 := by linarith
  refine ⟨div_pos (sub_pos.mpr hp) hd,div_pos (by norm_num) hd,?_,?_,?_,?_,?_,?_⟩
  all_goals
    field_simp [hd.ne']
    nlinarith

private theorem thirtytwo_rpow_three_fifths : (32:ℝ)^(3/5:ℝ)=8 := by
  rw [show (32:ℝ)=(2:ℝ)^5 by norm_num,← Real.rpow_natCast,← Real.rpow_mul (by norm_num : 0≤(2:ℝ))]
  norm_num

/-- Exact choices M=floor(n^beta), R=n^alpha satisfy all geometric cutoff
constraints, uniformly for every n≥32 and p>1. -/
theorem weakRate_cutoff_constraints (n : ℕ) (hn : 32≤n) (p : ℝ) (hp : 1<p) :
    let M := weakRateModeCutoff n p
    let R := weakRateRadiusCutoff n p
    0<M ∧ 2*M≤n ∧ 1≤R ∧ R≤(n:ℝ)/(8*(M:ℝ)^2) ∧
      (n:ℝ)^(weakRateBeta p)/2≤(M:ℝ) ∧ (M:ℝ)≤(n:ℝ)^(weakRateBeta p) := by
  let β := weakRateBeta p
  let α := weakRateAlpha p
  let M := weakRateModeCutoff n p
  let R := weakRateRadiusCutoff n p
  have hn32 : (32:ℝ)≤n := by exact_mod_cast hn
  have hn1 : (1:ℝ)≤n := by linarith
  have hn0 : 0<(n:ℝ) := by linarith
  obtain ⟨hβ,hα,hαβ,hβ1,_,_,_,_⟩ := weakRate_exponent_arithmetic p hp
  change 0<β at hβ
  change 0<α at hα
  change α+2*β≤2/5 at hαβ
  change β≤1/5 at hβ1
  have hT : 1≤(n:ℝ)^β := Real.one_le_rpow hn1 hβ.le
  have hMr : 1≤M := (Nat.one_le_floor_iff _).2 hT
  have hM : 0<M := by omega
  have hM1 : (1:ℝ)≤(M:ℝ) := by exact_mod_cast hMr
  have hM0 : 0<(M:ℝ) := Nat.cast_pos.mpr hM
  have hMle : (M:ℝ)≤(n:ℝ)^β := Nat.floor_le (Real.rpow_nonneg hn0.le _)
  have hMlt : (n:ℝ)^β < (M:ℝ)+1 := Nat.lt_floor_add_one _
  have hMlow : (n:ℝ)^β/2≤(M:ℝ) := by linarith
  have hR : 1≤R := Real.one_le_rpow hn1 hα.le
  have hR0 : 0≤R := by linarith
  have hM2 : (M:ℝ)^2≤(n:ℝ)^(2*β) := by
    calc
      _ ≤ ((n:ℝ)^β)^2 := pow_le_pow_left₀ hM0.le hMle 2
      _ = _ := by rw [← Real.rpow_natCast,← Real.rpow_mul hn0.le]; congr 1; ring
  have hN : (8:ℝ)≤(n:ℝ)^(1-(2*β+α)) := by
    calc
      _ = (32:ℝ)^(3/5:ℝ) := thirtytwo_rpow_three_fifths.symm
      _ ≤ (n:ℝ)^(3/5:ℝ) := Real.rpow_le_rpow (by norm_num) hn32 (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hwin : 8*(M:ℝ)^2*R≤(n:ℝ) := by
    calc
      _ ≤ 8*((n:ℝ)^(2*β))*R :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM2 (by norm_num)) hR0
      _ = 8*(n:ℝ)^(2*β+α) := by dsimp [R,weakRateRadiusCutoff]; rw [Real.rpow_add hn0]; ring
      _ ≤ (n:ℝ)^(1-(2*β+α))*(n:ℝ)^(2*β+α) :=
        mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hn0.le _)
      _ = _ := by rw [← Real.rpow_add hn0,show 1-(2*β+α)+(2*β+α)=1 by ring,Real.rpow_one]
  have hwin' : R≤(n:ℝ)/(8*(M:ℝ)^2) := by
    apply (le_div_iff₀ (by positivity)).2
    simpa only [mul_comm] using hwin
  have hMn : 2*M≤n := by
    have h := show (2:ℝ)*(M:ℝ)≤(n:ℝ) from calc
      _ ≤ 8*(M:ℝ)^2 := by nlinarith
      _ ≤ 8*(M:ℝ)^2*R := le_mul_of_one_le_right (by positivity) hR
      _ ≤ _ := hwin
    exact_mod_cast h
  exact ⟨hM,hMn,hR,hwin',hMlow,hMle⟩

/-- Every elementary cutoff term is at most n^{-β}, except the floor
reciprocal term, which is at most twice n^{-β}. -/
theorem weakRate_cutoff_terms (n : ℕ) (hn : 32≤n) (p : ℝ) (hp : 1<p) :
    let M := weakRateModeCutoff n p
    let R := weakRateRadiusCutoff n p
    let β := weakRateBeta p
    (M:ℝ)^4*R^3/(n:ℝ)≤(n:ℝ)^(-β) ∧
    (M:ℝ)^2*R^(1-p)≤(n:ℝ)^(-β) ∧
    (M:ℝ)^(2*p)*(n:ℝ)^(1-p)≤(n:ℝ)^(-β) ∧
    (M:ℝ)^2*R/(n:ℝ)≤(n:ℝ)^(-β) ∧
    1/(M:ℝ)≤2*(n:ℝ)^(-β) := by
  let β := weakRateBeta p
  let α := weakRateAlpha p
  let M := weakRateModeCutoff n p
  let R := weakRateRadiusCutoff n p
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  obtain ⟨hM,_,hR,_,hMlow,hMle⟩ := weakRate_cutoff_constraints n hn p hp
  obtain ⟨_,_,_,_,hbal1,hbal2,hoff,htest⟩ := weakRate_exponent_arithmetic p hp
  change 4*β+3*α-1= -β at hbal1
  change 2*β+α*(1-p)= -β at hbal2
  change 2*p*β+1-p≤ -β at hoff
  change 2*β+α-1≤ -β at htest
  change (n:ℝ)^β/2≤(M:ℝ) at hMlow
  change (M:ℝ)≤(n:ℝ)^β at hMle
  have hM0 : 0<(M:ℝ) := Nat.cast_pos.mpr hM
  have hR0 : 0≤R := le_trans zero_le_one hR
  have hMpow (k : ℕ) : (M:ℝ)^k≤(n:ℝ)^((k:ℝ)*β) := by
    calc
      _ ≤ ((n:ℝ)^β)^k := pow_le_pow_left₀ hM0.le hMle _
      _ = _ := by rw [← Real.rpow_natCast,← Real.rpow_mul hn0.le]; congr 1; ring
  have hRpow (k : ℕ) : R^k=(n:ℝ)^((k:ℝ)*α) := by
    dsimp [R,weakRateRadiusCutoff]
    rw [← Real.rpow_natCast,← Real.rpow_mul hn0.le]
    congr 1
    ring
  have hMp : (M:ℝ)^(2*p)≤(n:ℝ)^(2*p*β) := by
    calc
      _ ≤ ((n:ℝ)^β)^(2*p) := Real.rpow_le_rpow hM0.le hMle (by linarith)
      _ = _ := by rw [← Real.rpow_mul hn0.le]; congr 1; ring
  refine ⟨?_,?_,?_,?_,?_⟩
  · calc
      _ ≤ (n:ℝ)^(4*β)*(n:ℝ)^(3*α)/(n:ℝ) := by
        apply div_le_div_of_nonneg_right _ hn0.le
        rw [hRpow 3]
        exact mul_le_mul_of_nonneg_right (by simpa only [Nat.cast_ofNat] using hMpow 4)
          (Real.rpow_nonneg hn0.le _)
      _ = (n:ℝ)^(4*β+3*α-1) := by rw [Real.rpow_sub hn0,Real.rpow_one,Real.rpow_add hn0]
      _ = _ := by rw [hbal1]
  · calc
      _ ≤ (n:ℝ)^(2*β)*R^(1-p) :=
        mul_le_mul_of_nonneg_right (by simpa only [Nat.cast_ofNat] using hMpow 2) (Real.rpow_nonneg hR0 _)
      _ = (n:ℝ)^(2*β+α*(1-p)) := by dsimp [R,weakRateRadiusCutoff]; rw [← Real.rpow_mul hn0.le,← Real.rpow_add hn0]
      _ = _ := by rw [hbal2]
  · calc
      _ ≤ (n:ℝ)^(2*p*β)*(n:ℝ)^(1-p) := mul_le_mul_of_nonneg_right hMp (Real.rpow_nonneg hn0.le _)
      _ = (n:ℝ)^(2*p*β+1-p) := by rw [← Real.rpow_add hn0]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 hoff
  · calc
      _ ≤ (n:ℝ)^(2*β)*R/(n:ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by simpa only [Nat.cast_ofNat] using hMpow 2) hR0) hn0.le
      _ = (n:ℝ)^(2*β+α-1) := by dsimp [R,weakRateRadiusCutoff]; rw [Real.rpow_sub hn0,Real.rpow_one,Real.rpow_add hn0]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 htest
  · rw [Real.rpow_neg hn0.le,← div_eq_mul_inv]
    apply (div_le_div_iff₀ hM0 (Real.rpow_pos_of_pos hn0 _)).mpr
    linarith

#print axioms weakRate_exponent_arithmetic
#print axioms weakRate_cutoff_constraints
#print axioms weakRate_cutoff_terms
end SineSquareTail
