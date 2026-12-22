/- SPDX-License-Identifier: MIT -/
import AdaptiveCutoffArithmetic
import Mathlib.Analysis.PSeries
set_option warningAsError true
noncomputable section
open Finset
namespace SineSquareTail

def positiveDenominators (M : ℕ) : Finset ℕ := (range (M+1)).erase 0

def denominatorPowerSum (M : ℕ) (s : ℝ) : ℝ :=
  ∑ q∈positiveDenominators M, (q:ℝ)^s

def powerSeriesConst (s : ℝ) : ℝ := ∑' q : ℕ, (q:ℝ)^s

theorem powerSeriesConst_nonneg (s : ℝ) : 0≤powerSeriesConst s :=
  tsum_nonneg fun q => Real.rpow_nonneg (Nat.cast_nonneg q) _

theorem positiveDenominators_bounds {M q : ℕ} (hq : q∈positiveDenominators M) :
    0<q ∧ q≤M := by
  have h := Finset.mem_erase.mp hq
  exact ⟨Nat.pos_of_ne_zero h.1,Nat.le_of_lt_succ (Finset.mem_range.mp h.2)⟩

/-- A summable-power majorant avoids case-by-case logarithmic estimates:
factor out M^k, leaving a fixed convergent reciprocal power series. -/
theorem denominatorPowerSum_le (M : ℕ) (hM : 0<M) (s k : ℝ)
    (hk : 0≤k) (hsk : s-k < -1) :
    denominatorPowerSum M s≤(M:ℝ)^k*powerSeriesConst (s-k) := by
  have hs : Summable (fun q : ℕ => (q:ℝ)^(s-k)) :=
    (Real.summable_nat_rpow (p:=s-k)).mpr hsk
  have hM0 : 0<(M:ℝ) := by exact_mod_cast hM
  unfold denominatorPowerSum
  calc
    _ ≤ ∑ q∈positiveDenominators M, (M:ℝ)^k*(q:ℝ)^(s-k) := by
      apply Finset.sum_le_sum
      intro q hq
      have ⟨hq0,hqM⟩ := positiveDenominators_bounds hq
      have hqR : 0<(q:ℝ) := by exact_mod_cast hq0
      have hqMR : (q:ℝ)≤(M:ℝ) := by exact_mod_cast hqM
      calc
        _ = (q:ℝ)^k*(q:ℝ)^(s-k) := by rw [← Real.rpow_add hqR]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hqR.le hqMR hk)
          (Real.rpow_nonneg hqR.le _)
    _ = (M:ℝ)^k*∑ q∈positiveDenominators M,(q:ℝ)^(s-k) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hs.sum_le_tsum _ (fun q _ => Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (Real.rpow_nonneg hM0.le _)

def linearFirstExponent (p : ℝ) : ℝ := 4-2*p-1/p

def linearSecondExponent (p : ℝ) : ℝ := 5-3*p-1/p

def linearFirstSlackPower (p : ℝ) : ℝ := 1/(p-1)

theorem linearFirstSlack_sumability (p : ℝ) (hp : 1<p) :
    linearFirstExponent p-linearFirstSlackPower p < -1 := by
  have hp0 : 0<p := by linarith
  have ht : 0<p-1 := by linarith
  have hpoly : 0<2*p^3-7*p^2+7*p-1 := by
    let t := p-1
    have ht' : 0<t := ht
    have he : 2*p^3-7*p^2+7*p-1=2*t^3-t^2-t+1 := by unfold t; ring
    rw [he]
    by_cases h : t≤1
    · have hsq : t^2≤1 := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg ht'.le zero_le_one)]
      have hpos : 0<t^3 := pow_pos ht' 3
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hsq)]
    · have h1 : 1≤t := le_of_not_ge h
      nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr h1),
        mul_nonneg ht'.le (show 0≤t^2-1 by nlinarith)]
  unfold linearFirstExponent linearFirstSlackPower
  have he : (4-2*p-1/p-1/(p-1)+1)*(p*(p-1)) =
      -(2*p^3-7*p^2+7*p-1) := by field_simp [hp0.ne',ht.ne']; ring
  have hmul : 0<p*(p-1) := mul_pos hp0 ht
  have hneg : (4-2*p-1/p-1/(p-1)+1)*(p*(p-1)) < 0 := by
    rw [he]
    linarith
  have hlt : 4-2*p-1/p-1/(p-1)+1<0 := by
    by_contra! hh
    exact (not_lt_of_ge (mul_nonneg hh hmul.le)) hneg
  linarith

/-- First denominator-linear sum has the desired rate without a separate
harmonic/logarithmic residue count. -/
theorem adaptive_linear_first_bound (n : ℕ) (hn : 1≤n) (p : ℝ) (hp : 1<p)
    (hlarge : 8≤(n:ℝ)^(adaptiveExponent p))
    (hQlarge : 4≤(n:ℝ)^(1-adaptiveExponent p)) :
    let M := adaptiveModeCutoff n p
    let α := adaptiveExponent p
    denominatorPowerSum M (linearFirstExponent p)/(n:ℝ)≤
      powerSeriesConst (linearFirstExponent p-linearFirstSlackPower p)*(n:ℝ)^(-α) := by
  let M := adaptiveModeCutoff n p
  let α := adaptiveExponent p
  let k := linearFirstSlackPower p
  let s := linearFirstExponent p
  have hp0 : 0<p := by linarith
  have ht : 0<p-1 := by linarith
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  obtain ⟨hM,_,_,hMle,_,_⟩ := adaptive_cutoff_constraints n hn p hp hlarge hQlarge
  change (M:ℝ)≤(n:ℝ)^α/4 at hMle
  have hM0 : 0<(M:ℝ) := by exact_mod_cast hM
  have hk : 0≤k := by unfold k linearFirstSlackPower; positivity
  have hsum := denominatorPowerSum_le M hM s k hk (linearFirstSlack_sumability p hp)
  have hNα : 0<(n:ℝ)^α := Real.rpow_pos_of_pos hn0 _
  have hMle' : (M:ℝ)≤(n:ℝ)^α := by linarith
  have he : α*k=1-α := by
    unfold α k adaptiveExponent linearFirstSlackPower
    field_simp [hp0.ne',ht.ne']
    ring
  have hpow : (M:ℝ)^k≤(n:ℝ)^(1-α) := by
    calc
      _ ≤ ((n:ℝ)^α)^k := Real.rpow_le_rpow hM0.le hMle' hk
      _ = _ := by rw [← Real.rpow_mul hn0.le,he]
  have hC := powerSeriesConst_nonneg (s-k)
  calc
    _ ≤ ((M:ℝ)^k*powerSeriesConst (s-k))/(n:ℝ) :=
      div_le_div_of_nonneg_right hsum hn0.le
    _ ≤ ((n:ℝ)^(1-α)*powerSeriesConst (s-k))/(n:ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hC) hn0.le
    _ = _ := by
      rw [show (1-α:ℝ)=(-α)+1 by ring,Real.rpow_add hn0,Real.rpow_one]
      field_simp [hn0.ne']
      ring

#print axioms denominatorPowerSum_le
#print axioms linearFirstSlack_sumability
#print axioms adaptive_linear_first_bound
end SineSquareTail
