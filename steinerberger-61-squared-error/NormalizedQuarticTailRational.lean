/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticDenominatorTail
import NormalizedQuarticGapRational
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace NormalizedQuarticGap

def denominatorAggregate (b : ℕ→ℝ) (N : ℕ) : ℝ :=
  ∑' k : ℕ, (Nat.totient (k+N):ℝ)*b (k+N)

/-- With true per-rational component inequalities, the full total q≥2
is bounded by its q2 and q3 cases plus the absolutely summable q≥4 tail. -/
theorem denominatorAggregate_from_two_bound (b : ℕ→ℝ) (p : ℕ) (C : ℝ)
    (hp : 0<p) (hC : 0≤C) (hb0 : ∀ q≥2,0≤b q)
    (hb : ∀ q≥2,b q≤C*(qWeightMass q)^p/(q:ℝ)) :
    Summable (fun k : ℕ=>(Nat.totient (k+2):ℝ)*b (k+2)) ∧
      denominatorAggregate b 2≤
        C*((137/1000:ℝ)^p/2+2*(3/50:ℝ)^p/3+
          (267/500:ℝ)^p*(1/(4:ℝ)^(2*p)+1/((((2*p:ℕ):ℝ)-1)*(4:ℝ)^(2*p-1)))) := by
  have h := denominator_aggregate_tail_bound b 4 p C (267/500)
    (by decide) hp hC (by norm_num) (by intro q hq; exact hb0 q (by omega))
    (by intro q hq; exact hb q (by omega)) qWeightMass_tail_bound4
  have hs : Summable (fun k : ℕ=>(Nat.totient (k+2):ℝ)*b (k+2)) := by
    apply (summable_nat_add_iff 2).1
    simpa only [show ∀ k : ℕ,k+2+2=k+4 from fun k=>by omega] using h.1
  have h2 : b 2≤C*(137/1000:ℝ)^p/2 := by
    have hpow := pow_le_pow_left₀ (qWeightMass_pos 2 (by decide)).le W2_bounds.2.le p
    exact (hb 2 (by decide)).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC) (by norm_num))
  have h3 : b 3≤C*(3/50:ℝ)^p/3 := by
    have hpow := pow_le_pow_left₀ (qWeightMass_pos 3 (by decide)).le W3_bounds.2.le p
    exact (hb 3 (by decide)).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC) (by norm_num))
  refine ⟨hs,?_⟩
  unfold denominatorAggregate
  rw [←hs.sum_add_tsum_nat_add 2]
  have hh : (∑' k : ℕ, (Nat.totient (k+2+2):ℝ)*b (k+2+2)) =
      ∑' k : ℕ,(Nat.totient (k+4):ℝ)*b (k+4) := by
    apply tsum_congr
    intro k
    rw [show k+2+2=k+4 by omega]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.reduceAdd]
  have hφ2 : Nat.totient 2=1 := by decide
  have hφ3 : Nat.totient 3=2 := by decide
  rw [hφ2,hφ3]
  push_cast
  rw [hh]
  have ht : (∑' k : ℕ,(Nat.totient (k+4):ℝ)*b (k+4)) ≤
        C * (267/500:ℝ)^p * (1/(4:ℝ)^(2*p)+1/((2*(p:ℝ)-1)*(4:ℝ)^(2*p-1))) := by
    push_cast at h
    exact h.2
  calc
    _ ≤ 1*(C*(137/1000:ℝ)^p/2)+2*(C*(3/50:ℝ)^p/3)+
        C*(267/500:ℝ)^p*(1/(4:ℝ)^(2*p)+1/((2*(p:ℝ)-1)*(4:ℝ)^(2*p-1))) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left h2 (by norm_num)) (mul_le_mul_of_nonneg_left h3 (by norm_num))) ht
    _ = _ := by ring

theorem denominator_Bbar (b : ℕ→ℝ)
    (hb0 : ∀ q≥2,0≤b q) (hb : ∀ q≥2,b q≤(27/10)*(qWeightMass q)^3/(q:ℝ)) :
    Summable (fun k : ℕ=>(Nat.totient (k+2):ℝ)*b (k+2)) ∧
      denominatorAggregate b 2≤Bbar := by
  have h := denominatorAggregate_from_two_bound b 3 (27/10) (by decide) (by norm_num) hb0 hb
  exact ⟨h.1,h.2.trans_eq (by norm_num [Bbar])⟩

theorem denominator_Obar (b : ℕ→ℝ)
    (hb0 : ∀ q≥2,0≤b q) (hb : ∀ q≥2,b q≤(13/2)*(qWeightMass q)^4/(q:ℝ)) :
    Summable (fun k : ℕ=>(Nat.totient (k+2):ℝ)*b (k+2)) ∧
      denominatorAggregate b 2≤Obar := by
  have h := denominatorAggregate_from_two_bound b 4 (13/2) (by decide) (by norm_num) hb0 hb
  exact ⟨h.1,h.2.trans_eq (by norm_num [Obar])⟩

theorem denominator_Tbar (b : ℕ→ℝ)
    (hb0 : ∀ q≥7,0≤b q) (hb : ∀ q≥7,b q≤(27/10)*(qWeightMass q)^3/(q:ℝ)) :
    Summable (fun k : ℕ=>(Nat.totient (k+7):ℝ)*b (k+7)) ∧
      denominatorAggregate b 7≤Tbar := by
  have h := denominator_aggregate_tail_bound b 7 3 (27/10) (66/125) (by decide) (by decide)
    (by norm_num) (by norm_num) hb0 hb qWeightMass_tail_bound7
  exact ⟨h.1,h.2.trans_eq (by norm_num [Tbar])⟩

#print axioms denominator_Bbar
#print axioms denominator_Obar
#print axioms denominator_Tbar
end NormalizedQuarticGap
