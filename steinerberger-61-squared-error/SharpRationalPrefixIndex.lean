/- SPDX-License-Identifier: MIT -/
import SharpActualRationalProfiles
import SharpSubquadraticFourierWeights
import GeneralPAdaptivePartition
set_option warningAsError true
noncomputable section
open Finset Set
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

def sharpPositivePrefix (M : ℕ) : Finset ℕ := (Finset.range M).image Nat.succ

theorem sharpPositivePrefix_mem (M a : ℕ) : a∈sharpPositivePrefix M ↔ 0<a ∧ a≤M := by
  unfold sharpPositivePrefix
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    exact ⟨Nat.succ_pos _,Nat.succ_le_of_lt (Finset.mem_range.mp hj)⟩
  · rintro ⟨ha,haM⟩
    exact Finset.mem_image.mpr ⟨a-1,Finset.mem_range.mpr (by omega),by omega⟩

theorem sharpRationalCycle_fract_injective :
    Function.Injective (fun r : RationalCyclePoint => Int.fract (rationalCycleReal r)) := by
  intro r s h
  have hr := rationalCycleReal_mem r
  have hs := rationalCycleReal_mem s
  obtain ⟨k,hk⟩ := Int.fract_eq_fract.mp h
  have hklo : (-1:ℤ)<k := by exact_mod_cast (show (-1:ℝ)<(k:ℝ) by linarith [hr.1,hr.2,hs.1,hs.2])
  have hkhi : k<1 := by exact_mod_cast (show (k:ℝ)<1 by linarith [hr.1,hr.2,hs.1,hs.2])
  have hk0 : k=0 := by omega
  rw [hk0,Int.cast_zero] at hk
  exact rationalCycleReal_injective (sub_eq_zero.mp hk)

def sharpCycleNumerator (r : RationalCyclePoint) : ℕ := r.1.num.natAbs % r.1.den

theorem sharpCycleNumerator_lt (r : RationalCyclePoint) :
    sharpCycleNumerator r<r.1.den := Nat.mod_lt _ (Rat.den_pos _)

theorem sharpRationalCycle_fract_eq_ratio (r : RationalCyclePoint) :
    Int.fract (rationalCycleReal r)=(sharpCycleNumerator r:ℝ)/(r.1.den:ℝ) := by
  have hq0 : 0<(r.1.den:ℝ) := by exact_mod_cast Rat.den_pos r.1
  have hnum := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr r.2.1.le)
  have hrat : rationalCycleReal r=(r.1.num.natAbs:ℝ)/(r.1.den:ℝ) := by
    unfold rationalCycleReal
    rw [Rat.cast_def]
    congr 1
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℝ)) hnum.symm
  have hs : (r.1.num.natAbs:ℝ)=(sharpCycleNumerator r:ℝ)+
      (r.1.den:ℝ)*((r.1.num.natAbs/r.1.den:ℕ):ℝ) := by
    exact_mod_cast (Nat.mod_add_div r.1.num.natAbs r.1.den).symm
  rw [hrat,hs,add_div,show (r.1.den:ℝ)*((r.1.num.natAbs/r.1.den:ℕ):ℝ)/(r.1.den:ℝ)=
    ((r.1.num.natAbs/r.1.den:ℕ):ℝ) by field_simp [hq0.ne'],Int.fract_add_natCast]
  apply Int.fract_eq_self.mpr
  exact ⟨by positivity,(div_lt_one hq0).2 (by exact_mod_cast sharpCycleNumerator_lt r)⟩

/-- Finite actual root grid equals exactly the rational representatives
of denominator ≤ prefix length, with 1 represented by 0. -/
theorem sharpGroupRoots_prefix_eq (M : ℕ) :
    sharpGroupRoots (sharpPositivePrefix M)=
      (adaptiveCenters M).image (fun r => Int.fract (rationalCycleReal r)) := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨a,ha,hza⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨j,hja,hj⟩ := Finset.mem_image.mp hza
    have haP := (sharpPositivePrefix_mem M a).mp ha
    have hjlt := Finset.mem_range.mp hja
    by_cases hj0 : j=0
    · let r : RationalCyclePoint := ⟨(1:ℚ),by norm_num⟩
      apply Finset.mem_image.mpr
      refine ⟨r,mem_adaptiveCenters M r |>.mpr (by change (1:ℚ).den≤M;simp;omega),?_⟩
      rw [←hj,hj0]
      simp [r,rationalCycleReal]
    · let s : ℚ := (j:ℚ)/(a:ℚ)
      have haQ : 0<(a:ℚ) := by exact_mod_cast haP.1
      have hjQ : 0<(j:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hj0
      have hs0 : 0<s := div_pos hjQ haQ
      have hs1 : s<1 := (div_lt_one haQ).mpr (by exact_mod_cast hjlt)
      let r : RationalCyclePoint := ⟨s,⟨hs0,hs1.le⟩⟩
      have hden : s.den∣a := by
        have h := Rat.den_dvd (j:ℤ) (a:ℤ)
        have he : Rat.divInt (j:ℤ) (a:ℤ)=s := by simp [s,Rat.divInt_eq_div]
        rw [he] at h
        exact Int.natCast_dvd_natCast.mp (by exact_mod_cast h)
      have hrM : r∈adaptiveCenters M := (mem_adaptiveCenters M r).mpr
        ((Nat.le_of_dvd haP.1 hden).trans haP.2)
      apply Finset.mem_image.mpr
      refine ⟨r,hrM,?_⟩
      rw [←hj]
      have hr0 : rationalCycleReal r=(j:ℝ)/(a:ℝ) := by simp [r,s,rationalCycleReal]
      rw [hr0,Int.fract_eq_self.mpr]
      exact ⟨by positivity,(div_lt_one (by exact_mod_cast haP.1)).mpr (by exact_mod_cast hjlt)⟩
  · intro hz
    obtain ⟨r,hr,hz⟩ := Finset.mem_image.mp hz
    apply Finset.mem_biUnion.mpr
    refine ⟨r.1.den,(sharpPositivePrefix_mem M _).mpr ⟨Rat.den_pos _,(mem_adaptiveCenters M r).mp hr⟩,?_⟩
    apply Finset.mem_image.mpr
    exact ⟨sharpCycleNumerator r,Finset.mem_range.mpr (sharpCycleNumerator_lt r),
      (sharpRationalCycle_fract_eq_ratio r).symm.trans hz⟩

theorem sharpPrefix_weight_nonneg (a : ℕ) : 0≤ sharpFourierWeight a :=
  mul_nonneg (by positivity) (sineWeight_nonneg _)

theorem sharpPrefix_signed_fourier (n M : ℕ) (x : ℝ) :
    (∑ a∈sharpPositivePrefix M,sharpFourierWeight a*cosTailError n ((a:ℝ)*x))=
      -centeredErrorPrefix n M x := by
  unfold sharpPositivePrefix centeredErrorPrefix
  rw [Finset.sum_image (fun _ _ _ _ he=>Nat.succ.inj he)]
  rw [neg_mul,neg_neg,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [show Nat.succ a=a+1 by omega,sharpFourierWeight_shift,Nat.cast_add,Nat.cast_one]
  ring

#print axioms sharpGroupRoots_prefix_eq
#print axioms sharpPrefix_signed_fourier
end SineSquareTail
