/- SPDX-License-Identifier: MIT -/
import GeneralLpGeometry
import Mathlib.Analysis.PSeries

set_option warningAsError true
set_option maxHeartbeats 300000
noncomputable section
open Filter Set
open scoped Topology
namespace SineSquareTail

abbrev RationalCyclePoint := {r : ℚ // r ∈ Ioc 0 1}

theorem modeResonant_rat_iff (m : ℕ) (r : ℚ) :
    modeResonant m (r:ℝ) ↔ r.den ∣ m+1 := by
  constructor
  · rintro ⟨k,hk⟩
    have he : Rat.divInt k ((m:ℤ)+1) = r := by
      apply Rat.cast_injective (α:=ℝ)
      rw [Rat.cast_divInt,hk]
      push_cast
      field_simp
    have h := Rat.den_dvd k ((m:ℤ)+1)
    rw [he] at h
    exact Int.natCast_dvd_natCast.mp (by exact_mod_cast h)
  · rintro ⟨l,hl⟩
    refine ⟨r.num*(l:ℤ),?_⟩
    rw [Rat.cast_def]
    push_cast
    have hlR : (m:ℝ)+1 = (r.den:ℝ)*(l:ℝ) := by exact_mod_cast hl
    rw [hlR]
    field_simp [show (r.den:ℝ) ≠ 0 by exact_mod_cast (Rat.den_pos r).ne']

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

#print axioms modeResonant_rat_iff
#print axioms rationalCycle_den_rpow_summable
end SineSquareTail
