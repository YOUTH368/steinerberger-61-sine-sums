/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticWeightMassExact
import NormalizedQuarticWeightSeries
import NormalizedQuarticFullWeight
import NormalizedQuarticElementary
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Nat.Totient
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace NormalizedQuarticGap

theorem reciprocalPower_tail_summable (N s : ℕ) (hs : 1<s) :
    Summable (fun k : ℕ=>1/((k+N:ℕ):ℝ)^s) := by
  have h := (Real.summable_nat_rpow (p:=-(s:ℝ))).2 (by exact_mod_cast show -(s:ℤ)< -1 by omega)
  apply (summable_nat_add_iff N).2 at h
  simpa only [Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_natCast,one_div] using h

/-- Standard exact integral-test bound on the full tail from N, including
the first term. -/
theorem reciprocalPower_tail_bound (N s : ℕ) (hN : 0<N) (hs : 1<s) :
    (∑' k : ℕ,1/((k+N:ℕ):ℝ)^s) ≤ 1/(N:ℝ)^s+
      1/(((s:ℝ)-1)*(N:ℝ)^(s-1)) := by
  let f := fun x : ℝ=>x^(-(s:ℝ))
  have hR : 0<(N:ℝ) := by exact_mod_cast hN
  have hsR : (1:ℝ)<s := by exact_mod_cast hs
  have hA : AntitoneOn f (Ici (N:ℝ)) :=
    (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith : -(s:ℝ)≤0)).mono
      (fun x hx=> hR.trans_le hx)
  have hI := integrableOn_Ioi_rpow_of_lt (by linarith : -(s:ℝ)< -1) hR
  have hP : ∀ x∈Ioi (N:ℝ),0≤f x := fun x hx=>Real.rpow_nonneg (hR.trans hx).le _
  have ht := AntitoneOn.tsum_comp_add_le_integral N hA hI hP
  have he : ∑' k : ℕ,1/((k+N:ℕ):ℝ)^s =
      1/(N:ℝ)^s + ∑' k : ℕ,1/((k+N+1:ℕ):ℝ)^s := by
    rw [←(reciprocalPower_tail_summable N s hs).sum_add_tsum_nat_add 1]
    norm_num [Finset.sum_range_succ,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]
  rw [he]
  apply add_le_add_right
  have hEq : (∫ x in Ioi (N:ℝ), f x) = 1/(((s:ℝ)-1)*(N:ℝ)^(s-1)) := by
    unfold f
    rw [integral_Ioi_rpow_of_lt (by linarith : -(s:ℝ)< -1) hR]
    have ht : -(s:ℝ)+1 = -((s-1:ℕ):ℝ) := by
      rw [Nat.cast_sub (by omega)]
      ring
    rw [ht,Real.rpow_neg hR.le,Real.rpow_natCast,Nat.cast_sub (by omega)]
    have hden : (s:ℝ)-1≠0 := by linarith
    field_simp [hden,hR.ne']
    ring
  rw [←hEq]
  simpa only [f,Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_natCast,one_div] using ht

theorem W1_bounds : (7/11:ℝ)<qWeightMass 1 ∧ qWeightMass 1<100/157 := by
  rw [qWeightMass_one_exact]
  constructor
  · apply (lt_div_iff₀ Real.pi_pos).2
    linarith [pi_lt22over7]
  · apply (div_lt_iff₀ Real.pi_pos).2
    linarith [Real.pi_gt_d4]

theorem W2_bounds : (3/22:ℝ)<qWeightMass 2 ∧ qWeightMass 2<137/1000 := by
  rw [qWeightMass_two_exact]
  have h := W1_bounds
  rw [qWeightMass_one_exact] at h
  constructor <;> linarith

theorem W3_bounds : (157/2700:ℝ)<qWeightMass 3 ∧ qWeightMass 3<3/50 := by
  have h := qWeightMass_bounds 3 (by decide)
  norm_num at h
  constructor <;> linarith [Real.pi_gt_d4,pi_lt22over7]

theorem qWeightMass_tail_bound4 (q : ℕ) (hq : 4≤q) :
    qWeightMass q≤(267/500:ℝ)/(q:ℝ)^2 := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have h := (qWeightMass_bounds q (by omega)).2
  refine h.trans ?_
  have hden : 0<6*((q:ℝ)^2-1/4) := by nlinarith
  have hq2 : 0<(q:ℝ)^2 := by positivity
  apply (div_le_div_iff₀ hden hq2).2
  have hp := mul_le_mul_of_nonneg_right pi_lt22over7.le hq2.le
  nlinarith

theorem qWeightMass_tail_bound7 (q : ℕ) (hq : 7≤q) :
    qWeightMass q≤(66/125:ℝ)/(q:ℝ)^2 := by
  have hqR : (7:ℝ)≤q := by exact_mod_cast hq
  have h := (qWeightMass_bounds q (by omega)).2
  refine h.trans ?_
  have hden : 0<6*((q:ℝ)^2-1/4) := by nlinarith
  have hq2 : 0<(q:ℝ)^2 := by positivity
  apply (div_le_div_iff₀ hden hq2).2
  have hp := mul_le_mul_of_nonneg_right pi_lt22over7.le hq2.le
  nlinarith

/-- A generic per-denominator aggregate tail bound. The pointwise B/M
bounds can be supplied for actual profiles. No transport or mass identity
is asserted by this lemma. -/
theorem denominator_aggregate_tail_bound (b : ℕ→ℝ) (N p : ℕ)
    (C W : ℝ) (hN : 0<N) (hp : 0<p) (hC : 0≤C) (hW : 0≤W)
    (hb0 : ∀ q≥N,0≤b q)
    (hb : ∀ q≥N,b q≤C*(qWeightMass q)^p/(q:ℝ))
    (hWeight : ∀ q≥N,qWeightMass q≤W/(q:ℝ)^2) :
    Summable (fun k : ℕ=>(Nat.totient (k+N):ℝ)*b (k+N)) ∧
    (∑' k : ℕ,(Nat.totient (k+N):ℝ)*b (k+N)) ≤
    C*W^p*(1/(N:ℝ)^(2*p)+1/((((2*p:ℕ):ℝ)-1)*(N:ℝ)^(2*p-1))) := by
  have hcontrol : ∀ k : ℕ,(Nat.totient (k+N):ℝ)*b (k+N)≤
      C*W^p*(1/((k+N:ℕ):ℝ)^(2*p)) := by
    intro k
    let q := k+N
    have hq : N≤q := by omega
    have hq0 : 0<q := hN.trans_le hq
    have hqR : (0:ℝ)<q := by exact_mod_cast hq0
    have hφ : (Nat.totient q:ℝ)≤q := by exact_mod_cast Nat.totient_le q
    have hpow := pow_le_pow_left₀ (qWeightMass_pos q hq0).le (hWeight q hq) p
    change (Nat.totient q:ℝ)*b q≤_
    calc
      _≤(q:ℝ)*(C*(qWeightMass q)^p/(q:ℝ)) := mul_le_mul hφ (hb q hq) (hb0 q hq) hqR.le
      _=C*(qWeightMass q)^p := by field_simp
      _≤C*(W/(q:ℝ)^2)^p := mul_le_mul_of_nonneg_left hpow hC
      _=_ := by
        have he : ((k+N:ℕ):ℝ)=(q:ℝ) := rfl
        rw [he,div_pow,←pow_mul]
        ring
  have hs := (reciprocalPower_tail_summable N (2*p) (by omega)).mul_left (C*W^p)
  have hsum := hs.of_nonneg_of_le
    (fun k=>mul_nonneg (Nat.cast_nonneg _) (hb0 (k+N) (by omega))) hcontrol
  have hle := hsum.tsum_le_tsum hcontrol hs
  rw [tsum_mul_left] at hle
  refine ⟨hsum,hle.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hbound := reciprocalPower_tail_bound N (2*p) hN (by omega)
  exact hbound

#print axioms reciprocalPower_tail_bound
#print axioms W1_bounds
#print axioms W2_bounds
#print axioms W3_bounds
#print axioms qWeightMass_tail_bound4
#print axioms qWeightMass_tail_bound7
#print axioms denominator_aggregate_tail_bound
end NormalizedQuarticGap
