/- SPDX-License-Identifier: MIT -/
import MovingRingRationalGeometryJoined
import Mathlib.Analysis.PSeries
set_option warningAsError true
set_option maxHeartbeats 300000
noncomputable section
open Set Filter Stein61
namespace SineMovingRing
abbrev RationalCyclePoint := {r : ℚ // r ∈ Ioc 0 1}

theorem rational_cycle_num_le_den (r : RationalCyclePoint) : r.1.num.natAbs ≤ r.1.den := by
  have hn : 0≤r.1.num := Rat.num_nonneg.mpr r.2.1.le
  have hd : (0:ℚ)<(r.1.den:ℚ) := by exact_mod_cast Rat.den_pos r.1
  have hh := r.2.2
  rw [← Rat.num_div_den r.1] at hh
  have h := (div_le_iff₀ hd).mp hh
  rw [one_mul] at h
  have hi : r.1.num≤(r.1.den:ℤ) := by exact_mod_cast h
  have ha := Int.natAbs_of_nonneg hn
  exact_mod_cast (show (r.1.num.natAbs:ℤ) ≤ (r.1.den:ℤ) by rw [ha]; exact hi)

def rationalCycleCode (r : RationalCyclePoint) : Σ n : ℕ, Fin (n+1) :=
  ⟨r.1.den,⟨r.1.num.natAbs,Nat.lt_succ_of_le (rational_cycle_num_le_den r)⟩⟩

theorem rationalCycleCode_injective : Function.Injective rationalCycleCode := by
  intro r s h
  have hden : r.1.den=s.1.den := congrArg Sigma.fst h
  have hnum : r.1.num.natAbs=s.1.num.natAbs := congrArg (fun z : Σ n : ℕ, Fin (n+1) => z.2.val) h
  apply Subtype.ext
  apply Rat.ext _ hden
  have hr := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr r.2.1.le)
  have hs := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr s.2.1.le)
  rw [← hr,← hs,hnum]

/-- Summability of denominator power weights over all rational circle points.
Only the elementary O(q) count for a fixed denominator is needed. -/
theorem rationalCycle_den_rpow_summable (s : ℝ) (hs : 2<s) :
    Summable (fun r : RationalCyclePoint => (r.1.den:ℝ)^(-s)) := by
  let f : (Σ n : ℕ, Fin (n+1))→ℝ := fun z => (z.1:ℝ)^(-s)
  have hf : Summable f := by
    apply (summable_sigma_of_nonneg (f:=f) (fun z => Real.rpow_nonneg (Nat.cast_nonneg _) _)).2
    refine ⟨fun n => (hasSum_fintype (fun y : Fin (n+1) => f ⟨n,y⟩)).summable,?_⟩
    have hS : Summable (fun n : ℕ => 2*(n:ℝ)^(1-s)) :=
      (Real.summable_nat_rpow.mpr (show 1-s < -1 by linarith)).mul_left 2
    have hnonneg (n : ℕ) : 0 ≤ ∑' (y : Fin (n+1)), f ⟨n,y⟩ :=
      tsum_nonneg (fun _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have hterm (n : ℕ) : (∑' (y : Fin (n+1)), f ⟨n,y⟩) ≤ 2*(n:ℝ)^(1-s) := by
      simp only [f,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      by_cases hn : n=0
      · subst n
        simp [Real.zero_rpow (show -s≠0 by linarith),Real.zero_rpow (show 1-s≠0 by linarith)]
      · have hnR : 0<(n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have h1 : 1≤(n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        rw [sub_eq_add_neg,Real.rpow_add hnR,Real.rpow_one]
        push_cast
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (show (n:ℝ)+1≤2*(n:ℝ) by linarith) (Real.rpow_nonneg hnR.le (-s))
    exact hS.of_nonneg_of_le hnonneg hterm
  change Summable (f ∘ rationalCycleCode)
  exact hf.comp_injective rationalCycleCode_injective


/-- A moving-ring rational atomic test is second order in its width whenever
the nonnegative atom masses have the standard denominator bound. -/
theorem movingRing_atomic_quadratic (p D : ℝ) (hp : 1<p) (hD : 0≤D)
    (mass : RationalCyclePoint→ℝ)
    (hm0 : ∀ r,0≤mass r)
    (hm : ∀ r,mass r≤D/(r.1.den:ℝ)^(2*p+1)) :
    ∃ C : ℝ, 0≤C ∧ ∀ a : ℝ, 0<a →
      (∑' r : RationalCyclePoint,movingRing a (r.1:ℝ)*mass r)≤a^2*C := by
  let H (r : RationalCyclePoint) := D*(r.1.den:ℝ)^(-2*p)
  have hH : Summable H := by
    unfold H
    simpa only [neg_mul] using (rationalCycle_den_rpow_summable (2*p) (by linarith)).mul_left D
  let C := (∑' r,H r)/2
  have hC : 0≤C := by
    unfold C
    exact div_nonneg (tsum_nonneg fun _=>by unfold H; positivity) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro a ha
  have hterm0 (r : RationalCyclePoint) : 0≤movingRing a (r.1:ℝ)*mass r :=
    mul_nonneg (movingRing_nonneg _ _) (hm0 r)
  have hterm (r : RationalCyclePoint) :
      movingRing a (r.1:ℝ)*mass r≤(a^2/2)*H r := by
    have hq : 0<(r.1.den:ℝ) := by exact_mod_cast Rat.den_pos r.1
    calc
      _≤((a^2/2)*(r.1.den:ℝ))*(D/(r.1.den:ℝ)^(2*p+1)) :=
        mul_le_mul (movingRing_rational_majorant a ha r.1 r.2) (hm r) (hm0 r) (by positivity)
      _=(a^2/2)*H r := by
        unfold H
        rw [div_eq_mul_inv D ((r.1.den:ℝ)^(2*p+1)),← Real.rpow_neg hq.le,
          show -(2*p+1)=(-1:ℝ)+(-2*p) by ring,Real.rpow_add hq,Real.rpow_neg_one]
        field_simp
  have hs := hH.mul_left (a^2/2)
  have hs' := hs.of_nonneg_of_le hterm0 hterm
  calc
    _≤∑' r : RationalCyclePoint,(a^2/2)*H r := hs'.tsum_le_tsum hterm hs
    _=a^2*C := by rw [tsum_mul_left]; unfold C; ring

#print axioms movingRing_atomic_quadratic
end SineMovingRing
