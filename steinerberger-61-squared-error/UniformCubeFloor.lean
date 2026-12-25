/- SPDX-License-Identifier: MIT -/
import StrongCubicGrid
import NormalizedQuarticBandFloor
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace NormalizedQuarticBox
attribute [local irreducible] strongP2 strongP3
open SineResonance

theorem strongPsum_eq_sum (q n:Nat) :
    strongPsum q n=∑ k∈Finset.range n,pden*(4*q^2)/(4*q^2*(k+1)^2-1) := by
  induction n with
  | zero => simp [strongPsum]
  | succ n ih =>
    rw [strongPsum,List.range_succ,List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil]
    change strongPsum q n+pden*(4*q^2)/(4*q^2*(n+1)^2-1)=_
    rw [ih,Finset.sum_range_succ]

theorem strongPlookup (q n:Nat) (hq:q=2∨q=3) (hn:n<17) :
    (if q=2 then strongP2 else strongP3)[n]! = strongPsum q n := by
  rcases hq with rfl|rfl
  · rw [if_pos rfl,strongP2_correct]; simp [hn]
  · rw [if_neg (by decide : 3≠2),strongP3_correct]; simp [hn]

theorem strongFloorWeight (q k:Nat) (hq:0<q) :
    ((pden*(4*q^2)/(4*q^2*(k+1)^2-1):Nat):ℝ)/(pden:ℝ)≤
      (4*(q:ℝ)^2)/(4*(q:ℝ)^2*((k+1:Nat):ℝ)^2-1) := by
  have hp : 0<(pden:ℝ) := by norm_num [pden]
  have hqr : (1:ℝ)≤q := by exact_mod_cast hq
  have hkr : (1:ℝ)≤(k+1:Nat) := by exact_mod_cast (show 1≤k+1 by omega)
  have hden0 : 0<4*q^2*(k+1)^2 := by positivity
  have hden : 1≤4*q^2*(k+1)^2 := by omega
  have hd : 0<4*(q:ℝ)^2*((k+1:Nat):ℝ)^2-1 := by
    have hprod : 1≤(q:ℝ)^2*((k+1:Nat):ℝ)^2 :=
      one_le_mul_of_one_le_of_one_le (by nlinarith) (by nlinarith)
    linarith
  have h := Nat.cast_div_le (m:=pden*(4*q^2)) (n:=4*q^2*(k+1)^2-1) (α:=ℝ)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hden,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow] at h
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at h
  calc
    _ ≤ ((pden:ℝ)*(4*(q:ℝ)^2)/(4*(q:ℝ)^2*((k+1:Nat):ℝ)^2-1))/(pden:ℝ) :=
      div_le_div_of_nonneg_right h hp.le
    _ = _ := by field_simp

/-- A conservative height: keep at most sixteen positive reciprocal terms
even if the interval lies much further from the origin. -/
theorem strongBand_interval_lower (q:Nat) (hq:q=2∨q=3)
    (S : Finset ℕ) (w : ℕ→ℝ) (B:Nat)
    (a b:ℤ) (x:ℝ)
    (ha : (a:ℝ)/6≤x) (hb : x≤(b:ℝ)/6) (hB:|x|≤(B:ℝ))
    (hw:∀k∈S,0≤w k) (hcontains:∀k:Nat,0<k→k≤16→k∈S)
    (hweight:∀k∈S,0<k→
      ((if q=2 then 582/1000 else 59/100):ℝ)*(4*(q:ℝ)^2)/(4*(q:ℝ)^2*(k:ℝ)^2-1)≤w k) :
    (strongL q a b:ℝ)/(den:ℝ)≤weightedBandKernel S w B x := by
  let n := min (minAbsInt a b/6) 16
  let cn : Nat := if q=2 then 582 else 59
  let cd : Nat := if q=2 then 1000 else 100
  have hq0 : 0<q := by rcases hq with rfl|rfl <;> decide
  have hcn : 0<cn := by unfold cn; split <;> decide
  have hcd : 0<cd := by unfold cd; split <;> decide
  have hn16 : n≤16 := min_le_right _ _
  change ((if maxAbsInt a b=0 then 0 else
    den*cn*6*(if q=2 then strongP2 else strongP3)[n]!/(cd*2*maxAbsInt a b*pden):Nat):ℝ)/(den:ℝ)≤_
  split
  · simp only [Nat.cast_zero,zero_div]
    exact weightedBandKernel_nonneg S w B x hw
  · rename_i hM
    obtain ⟨hn,hx⟩ := interval_abs_scaled a b 6 (by decide) x ha hb
    have hnR : (n:ℝ)≤((minAbsInt a b/6:Nat):ℝ) := by exact_mod_cast (min_le_left (minAbsInt a b/6) 16)
    have hn' : (n:ℝ)≤|x| := hnR.trans hn
    rw [strongPlookup q n hq (by omega),strongPsum_eq_sum]
    apply weightedBand_floor_lower S w B 6 n (maxAbsInt a b) cn cd
      (fun i=>pden*(4*q^2)/(4*q^2*(i+1)^2-1)) x (by decide) (Nat.pos_of_ne_zero hM) hcd hn' hx hB hw
    · intro i hi
      have hi' := Finset.mem_range.1 hi
      exact hcontains (i+1) (by omega) (by omega)
    · intro i hi
      have hi' := Finset.mem_range.1 hi
      have hmem := hcontains (i+1) (by omega) (by omega)
      have hh := mul_le_mul_of_nonneg_left (strongFloorWeight q i hq0) (by positivity : 0≤(cn:ℝ)/(cd:ℝ))
      apply hh.trans
      have hw' := hweight (i+1) hmem (by omega)
      have hcoef : (cn:ℝ)/(cd:ℝ)= (if q=2 then 582/1000 else 59/100) := by unfold cn cd; split <;> norm_num [*]
      rw [hcoef]
      simpa only [mul_div_assoc] using hw'

end NormalizedQuarticBox

#print axioms NormalizedQuarticBox.strongBand_interval_lower
