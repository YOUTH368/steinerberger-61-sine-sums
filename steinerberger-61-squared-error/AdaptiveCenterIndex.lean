/- SPDX-License-Identifier: MIT -/
import AdaptiveDWeighted
set_option warningAsError true
noncomputable section
open Finset
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global

def adaptiveNumerator (r : RationalCyclePoint) : ℕ :=
  r.1.num.natAbs % r.1.den

theorem adaptiveNumerator_lt (r : RationalCyclePoint) :
    adaptiveNumerator r < r.1.den :=
  Nat.mod_lt _ (Rat.den_pos r.1)

theorem adaptiveNumerator_coprime (r : RationalCyclePoint) :
    Nat.Coprime r.1.den (adaptiveNumerator r) := by
  unfold adaptiveNumerator
  have hc := r.1.reduced.symm
  change Nat.gcd r.1.den (r.1.num.natAbs % r.1.den)=1
  rw [Nat.gcd_comm,← Nat.gcd_rec]
  exact hc

theorem adaptiveNumerator_injective_same_den (r s : RationalCyclePoint)
    (hd : r.1.den=s.1.den) (hn : adaptiveNumerator r=adaptiveNumerator s) :
    r=s := by
  have hrpos : 0<r.1.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr r.2.1).ne'
  have hspos : 0<s.1.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr s.2.1).ne'
  have hrle := rational_cycle_num_le_den r
  have hsle := rational_cycle_num_le_den s
  have hnum : r.1.num.natAbs=s.1.num.natAbs := by
    unfold adaptiveNumerator at hn
    by_cases he : r.1.num.natAbs=r.1.den
    · rw [he,Nat.mod_self] at hn
      by_cases hse : s.1.num.natAbs=s.1.den
      · rw [he,hse,hd]
      · have hsl : s.1.num.natAbs<s.1.den := lt_of_le_of_ne hsle hse
        rw [Nat.mod_eq_of_lt hsl] at hn
        omega
    · have hrl : r.1.num.natAbs<r.1.den := lt_of_le_of_ne hrle he
      rw [Nat.mod_eq_of_lt hrl] at hn
      by_cases hse : s.1.num.natAbs=s.1.den
      · rw [hse,Nat.mod_self] at hn
        omega
      · rwa [Nat.mod_eq_of_lt (lt_of_le_of_ne hsle hse)] at hn
  apply Subtype.ext
  apply Rat.ext _ hd
  rw [← Int.natAbs_of_nonneg (Rat.num_nonneg.mpr r.2.1.le),
    ← Int.natAbs_of_nonneg (Rat.num_nonneg.mpr s.2.1.le),hnum]

/-- Reduced representatives in (0,1] map bijectively into residues 0≤a<q
on each denominator fiber, including the integer point 1→0 mod 1. -/
theorem adaptiveNumerator_gap (r : RationalCyclePoint) (m : ℕ) :
    circleGap ((m:ℝ)*rationalCycleReal r)=
      circleGap (((m:ℝ)*(adaptiveNumerator r:ℝ))/(r.1.den:ℝ)) := by
  have hq0 : 0<(r.1.den:ℝ) := by exact_mod_cast Rat.den_pos r.1
  have hnum := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr r.2.1.le)
  have hrat : rationalCycleReal r=(r.1.num.natAbs:ℝ)/(r.1.den:ℝ) := by
    unfold rationalCycleReal
    rw [Rat.cast_def]
    congr 1
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℝ)) hnum.symm
  have hs : (r.1.num.natAbs:ℝ)=(adaptiveNumerator r:ℝ)+
      (r.1.den:ℝ)*((r.1.num.natAbs/r.1.den:ℕ):ℝ) := by
    exact_mod_cast (Nat.mod_add_div r.1.num.natAbs r.1.den).symm
  have he : (m:ℝ)*rationalCycleReal r=
      ((m:ℝ)*(adaptiveNumerator r:ℝ))/(r.1.den:ℝ)+
      ((m*(r.1.num.natAbs/r.1.den):ℕ):ℝ) := by
    rw [hrat,hs,Nat.cast_mul]
    field_simp [hq0.ne']
  rw [he,circleGap,circleGap,Int.fract_add_natCast]

def adaptiveCenterD (M : ℕ) (r : RationalCyclePoint) : ℝ := by
  classical
  exact 1+∑ m∈range M, if modeResonant m (rationalCycleReal r) then 0 else
    (4/Real.pi*sineWeight m)*(circleGap (((m:ℝ)+1)*rationalCycleReal r))⁻¹

theorem adaptiveCenterD_eq_residue (M : ℕ) (r : RationalCyclePoint) :
    adaptiveCenterD M r=adaptiveD r.1.den M (adaptiveNumerator r)
      (fun m => 4/Real.pi*sineWeight (m-1)) := by
  unfold adaptiveCenterD adaptiveD
  rw [Finset.sum_range_succ']
  have h0 : (if (0:ℕ)=0 then (1:ℝ) else 4/Real.pi*sineWeight (0-1))*
      adaptiveColumn r.1.den (adaptiveNumerator r) 0=1 := by simp [adaptiveColumn]
  rw [h0,add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  have hres : modeResonant m (rationalCycleReal r) ↔ r.1.den∣m+1 :=
    modeResonant_rat_iff m r.1
  have hgap := adaptiveNumerator_gap r (m+1)
  rw [hres]
  simp only [adaptiveColumn,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel]
  push_cast at hgap
  rw [hgap]
  split_ifs
  · simp
  · push_cast
    rfl

#print axioms adaptiveNumerator_coprime
#print axioms adaptiveNumerator_injective_same_den
#print axioms adaptiveNumerator_gap
#print axioms adaptiveCenterD_eq_residue
end SineSquareTail
