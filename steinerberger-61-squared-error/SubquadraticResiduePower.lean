/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
set_option warningAsError true
noncomputable section
open MeasureTheory intervalIntegral Finset
namespace SharpGrouping

/-- Explicit finite power-sum bound in the integrable singular range. -/
theorem shifted_power_sum_le (r : ℝ) (hr : 0<r) (hr1 : r<1) (n : ℕ) :
    (∑ k∈range n,((k:ℝ)+1)^(-r))≤(n:ℝ)^(1-r)/(1-r) := by
  have hd : 0<1-r := by linarith
  induction n with
  | zero => simp [Real.zero_rpow hd.ne']
  | succ n ih =>
      have hn : 0≤(n:ℝ) := Nat.cast_nonneg _
      have hn1 : 0<(n:ℝ)+1 := by linarith
      have hg : IntervalIntegrable (fun x : ℝ => x^(-r)) volume (n:ℝ) ((n:ℝ)+1) :=
        intervalIntegrable_rpow' (by linarith)
      have hmono : ∫ x in (n:ℝ)..((n:ℝ)+1), ((n:ℝ)+1)^(-r) ≤
          ∫ x in (n:ℝ)..((n:ℝ)+1), x^(-r) := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) (by simp) hg
        intro x hx
        exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hx.2.le (by linarith)
      have hstep : ((n:ℝ)+1)^(-r) ≤
          (((n:ℝ)+1)^(1-r)-(n:ℝ)^(1-r))/(1-r) := by
        rw [integral_rpow (Or.inl (by linarith : -1< -r))] at hmono
        simp only [intervalIntegral.integral_const, add_sub_cancel_left, one_smul] at hmono
        convert hmono using 1; ring
      rw [Finset.sum_range_succ, Nat.cast_succ]
      calc
        _ ≤ (n:ℝ)^(1-r)/(1-r)+(((n:ℝ)+1)^(1-r)-(n:ℝ)^(1-r))/(1-r) := add_le_add ih hstep
        _ = _ := by ring

theorem positive_residue_power_sum_le (r : ℝ) (hr : 0<r) (hr1 : r<1) (a : ℕ) (_ha : 0<a) :
    (∑ i∈Ico 1 a,(i:ℝ)^(-r))≤(a:ℝ)^(1-r)/(1-r) := by
  rw [Finset.sum_Ico_eq_sum_range]
  push_cast
  simp_rw [add_comm (1:ℝ)]
  have hc : ((a-1:ℕ):ℝ)≤(a:ℝ) := by exact_mod_cast Nat.sub_le a 1
  exact (shifted_power_sum_le r hr hr1 (a-1)).trans
    (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hc (by linarith)) (by linarith))

/-- Multiplication by a coprime number permutes the positive residues
modulo a. This statement includes the vacuous case a=1. -/
theorem sum_positive_residue_mul_mod (a b : ℕ) (ha : 0<a) (hab : Nat.Coprime a b)
    (f : ℕ→ℝ) :
    (∑ i∈Ico 1 a,f ((b*i)%a))=∑ i∈Ico 1 a,f i := by
  classical
  let S := Ico 1 a
  let e (i : ℕ) := (b*i)%a
  have hsub : S.image e⊆S := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    have hi' := Finset.mem_Ico.mp hi
    have hlt : e i<a := Nat.mod_lt _ ha
    have hpos : 0<e i := by
      by_contra! h
      have he : e i=0 := Nat.eq_zero_of_le_zero h
      have hm : b*i ≡ b*0 [MOD a] := by
        change (b*i)%a=(b*0)%a
        simpa [e] using he
      have hc := Nat.ModEq.cancel_left_of_coprime hab hm
      change i%a=0%a at hc
      rw [Nat.mod_eq_of_lt hi'.2, Nat.zero_mod] at hc
      omega
    exact Finset.mem_Ico.mpr ⟨hpos,hlt⟩
  have hinj : Set.InjOn e (↑S : Set ℕ) := by
    intro i hi j hj h
    have hi' := Finset.mem_Ico.mp hi
    have hj' := Finset.mem_Ico.mp hj
    have hm : b*i ≡ b*j [MOD a] := h
    have hc := Nat.ModEq.cancel_left_of_coprime hab hm
    change i%a=j%a at hc
    simpa [Nat.mod_eq_of_lt hi'.2,Nat.mod_eq_of_lt hj'.2] using hc
  have hcard := Finset.card_image_of_injOn hinj
  have himage : S.image e=S := Finset.eq_of_subset_of_card_le hsub (by rw [hcard])
  change (∑ i∈S,f (e i))=∑ i∈S,f i
  rw [←Finset.sum_image (fun i hi j hj h => hinj hi hj h),himage]

private theorem sum_positive_residue_reflect (a : ℕ) (f : ℕ→ℝ) :
    (∑ i∈Ico 1 a,f (a-i))=∑ i∈Ico 1 a,f i := by
  classical
  let S := Ico 1 a
  let e (i : ℕ) := a-i
  have hsub : S.image e⊆S := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    have hi' := Finset.mem_Ico.mp hi
    apply Finset.mem_Ico.mpr
    dsimp [e]
    omega
  have hinj : Set.InjOn e (↑S : Set ℕ) := by
    intro i hi j hj h
    have hi' := Finset.mem_Ico.mp hi
    have hj' := Finset.mem_Ico.mp hj
    dsimp [e] at h
    omega
  have hcard := Finset.card_image_of_injOn hinj
  have himage : S.image e=S := Finset.eq_of_subset_of_card_le hsub (by rw [hcard])
  change (∑ i∈S,f (e i))=∑ i∈S,f i
  rw [←Finset.sum_image (fun i hi j hj h => hinj hi hj h),himage]

/-- Exact positive-residue majorant for a reciprocal distance raised to
a power less than one. -/
theorem reciprocal_min_power_sum_le (r : ℝ) (hr : 0<r) (hr1 : r<1) (a : ℕ) (ha : 0<a) :
    (∑ i∈Ico 1 a,((min i (a-i):ℕ):ℝ)^(-r)) ≤ 2*(a:ℝ)^(1-r)/(1-r) := by
  have hpair (i : ℕ) :
      ((min i (a-i):ℕ):ℝ)^(-r) ≤ (i:ℝ)^(-r)+((a-i:ℕ):ℝ)^(-r) := by
    rcases le_total i (a-i) with h|h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right h]
      exact le_add_of_nonneg_left (by positivity)
  calc
    _ ≤ ∑ i∈Ico 1 a,((i:ℝ)^(-r)+((a-i:ℕ):ℝ)^(-r)) := Finset.sum_le_sum fun i _ => hpair i
    _ = 2*(∑ i∈Ico 1 a,(i:ℝ)^(-r)) := by
      rw [Finset.sum_add_distrib,sum_positive_residue_reflect a (fun i => (i:ℝ)^(-r))]
      ring
    _ ≤ 2*((a:ℝ)^(1-r)/(1-r)) := mul_le_mul_of_nonneg_left
      (positive_residue_power_sum_le r hr hr1 a ha) (by norm_num)
    _ = _ := by ring

/-- Uniform coprime residue-distance sum used in the subquadratic pair
estimate. The term is the reciprocal of normalized distance to the nearest
integer, written using exact integer modular residues. -/
theorem coprime_reciprocal_distance_sum_le (r : ℝ) (hr : 0<r) (hr1 : r<1)
    (a b : ℕ) (ha : 0<a) (hab : Nat.Coprime a b) :
    (∑ i∈Ico 1 a,((a:ℝ)/((min ((b*i)%a) (a-(b*i)%a):ℕ):ℝ))^r)≤
      2*(a:ℝ)/(1-r) := by
  have haR : 0<(a:ℝ) := by exact_mod_cast ha
  rw [sum_positive_residue_mul_mod a b ha hab (fun j => ((a:ℝ)/((min j (a-j):ℕ):ℝ))^r)]
  have hterm (j : ℕ) : ((a:ℝ)/((min j (a-j):ℕ):ℝ))^r =
      (a:ℝ)^r*((min j (a-j):ℕ):ℝ)^(-r) := by
    rw [Real.div_rpow haR.le (Nat.cast_nonneg _),Real.rpow_neg (Nat.cast_nonneg _),div_eq_mul_inv]
  simp_rw [hterm,←Finset.mul_sum]
  calc
    _ ≤ (a:ℝ)^r*(2*(a:ℝ)^(1-r)/(1-r)) :=
      mul_le_mul_of_nonneg_left (reciprocal_min_power_sum_le r hr hr1 a ha) (by positivity)
    _ = 2*((a:ℝ)^r*(a:ℝ)^(1-r))/(1-r) := by ring
    _ = _ := by rw [←Real.rpow_add haR,show r+(1-r)=1 by ring,Real.rpow_one]

#print axioms shifted_power_sum_le
#print axioms sum_positive_residue_mul_mod
#print axioms coprime_reciprocal_distance_sum_le
end SharpGrouping
