import ActualPResonanceMass
import GeneralLpUniformEnvelope
import GeneralLpPrefixIntegrable
import AdaptiveCenterIndex
import GeneralLpLocalProfile
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/- SPDX-License-Identifier: MIT -/



set_option warningAsError true
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace SineSquareTail
open SineGeneralP Stein61Rate Stein61Fourier

/-- Small-window scalar estimate retaining an integrable fractional power. -/
theorem cosTailErrorProfile_dilated_small_abs (p a y : ℝ) (hp : 1<p)
    (ha : 1≤a) (hy : y≠0) (hy1 : |y|≤1) :
    |cosTailErrorProfile (a*y)|≤(logSinRateConst+2*p)*|y|^(-1/(2*p)) := by
  have hp0 : 0<p := by linarith
  have hA : 1≤logSinRateConst+2*p := by linarith [logSinRateConst_nonneg]
  have hy0 := abs_pos.mpr hy
  have ha0 : 0<a := by linarith
  have hxy : a*y≠0 := mul_ne_zero ha0.ne' hy
  have habs : |y|≤|a*y| := by rw [abs_mul,abs_of_pos ha0];exact le_mul_of_one_le_left hy0.le ha
  apply (Real.rpow_le_rpow_iff (abs_nonneg _) (by positivity) hp0).mp
  rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg hy0.le _),← Real.rpow_mul hy0.le,
    show (-1/(2*p))*p=-(1/2:ℝ) by field_simp]
  refine (cosTailErrorProfile_power_bound p hp0 (a*y) hxy).trans ?_
  unfold localLpEnvelope
  split_ifs with hsmall
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hy0 habs (by norm_num)) (by positivity)
  · have hc : |a*y|^(-p)≤1 := by
      have h := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hsmall) (show -p≤0 by linarith)
      simpa using h
    have h1 : (1:ℝ)≤(logSinRateConst+2*p)^p := by simpa using Real.rpow_le_rpow (by norm_num : 0≤(1:ℝ)) hA hp0.le
    have h2 : (1:ℝ)≤|y|^(-(1/2):ℝ) := by
      have h := Real.rpow_le_rpow_of_exponent_ge hy0 hy1 (by norm_num : -(1/2:ℝ)≤0)
      simpa using h
    exact hc.trans (one_le_mul_of_one_le_of_one_le h1 h2)

/-- Far-field scalar estimate, including the |z|=1 endpoint. -/
theorem cosTailErrorProfile_far_abs (z : ℝ) (hz : 1≤|z|) :
    |cosTailErrorProfile z|≤(logSinRateConst+2)/|z| := by
  have hz0 : 0 < |z| := by linarith
  have hA : (1:ℝ)≤logSinRateConst+2 := by linarith [logSinRateConst_nonneg]
  have h := cosTailErrorProfile_power_bound 1 zero_lt_one z (abs_pos.mp hz0)
  rw [Real.rpow_one] at h
  refine h.trans ?_
  unfold localLpEnvelope
  split_ifs with hsmall
  · have he : |z|=1 := le_antisymm hsmall hz
    simp [he]
  · rw [Real.rpow_neg_one]
    rw [div_eq_mul_inv]
    exact le_mul_of_one_le_left (by positivity) hA

/-- Denominator-q pointwise envelopes for actual finite resonant profiles. -/
theorem resonant_prefixProfile_small_abs (p : ℝ) (hp : 1<p) (r y : ℝ) (q M : ℕ)
    (hq : 0<q) (hy : y≠0) (hy1 : |y|≤1)
    (hc : ∀m : ℕ, ((m:ℝ)+1)*r ∈ Set.range (Int.cast : ℤ→ℝ) ↔ q ∣ m+1) :
    |centeredPrefixProfile M r y|≤((2*Real.pi/9)/(q:ℝ)^2)*
      ((logSinRateConst+2*p)*|y|^(-1/(2*p))) := by
  let w := centerProfileWeight r
  let A := (logSinRateConst+2*p)*|y|^(-1/(2*p))
  have hA0 : 0≤logSinRateConst+2*p := by linarith [logSinRateConst_nonneg]
  have hA : 0≤A := by dsimp [A];positivity
  have hw (m : ℕ) : 0≤w m := centerProfileWeight_nonneg r m
  rw [prefix_profile_eq_weighted,abs_neg]
  calc
    _ ≤ ∑ m∈Finset.range M,|w m*cosTailErrorProfile (((m:ℝ)+1)*y)| := Finset.abs_sum_le_sum_abs .. 
    _ = ∑ m∈Finset.range M,w m*|cosTailErrorProfile (((m:ℝ)+1)*y)| := by
      apply Finset.sum_congr rfl
      intro m _
      rw [abs_mul,abs_of_nonneg (hw m)]
    _ ≤ ∑ m∈Finset.range M,w m*A := by
      apply Finset.sum_le_sum
      intro m _
      exact mul_le_mul_of_nonneg_left (cosTailErrorProfile_dilated_small_abs p ((m:ℝ)+1) y hp (by linarith [Nat.cast_nonneg (α:=ℝ) m]) hy hy1) (hw m)
    _ = (∑ m∈Finset.range M,w m)*A := by rw [Finset.sum_mul]
    _ ≤ ((2*Real.pi/9)/(q:ℝ)^2)*A :=
      mul_le_mul_of_nonneg_right (((centerProfileWeight_summable r).sum_le_tsum _ (fun m _ => hw m)).trans
        (resonant_centerWeight_sum_bound r q hq hc)) hA

theorem resonant_prefixProfile_far_abs (r y : ℝ) (q M : ℕ)
    (hq : 0<q) (hy : 1≤|y|)
    (hc : ∀m : ℕ, ((m:ℝ)+1)*r ∈ Set.range (Int.cast : ℤ→ℝ) ↔ q ∣ m+1) :
    |centeredPrefixProfile M r y|≤((2*Real.pi/9)/(q:ℝ)^2)*
      ((logSinRateConst+2)/((q:ℝ)*|y|)) := by
  let w := centerProfileWeight r
  let A := (logSinRateConst+2)/((q:ℝ)*|y|)
  have hA0 : 0≤logSinRateConst+2 := by linarith [logSinRateConst_nonneg]
  have hA : 0≤A := by dsimp [A];positivity
  have hw (m : ℕ) : 0≤w m := centerProfileWeight_nonneg r m
  rw [prefix_profile_eq_weighted,abs_neg]
  calc
    _ ≤ ∑ m∈Finset.range M,|w m*cosTailErrorProfile (((m:ℝ)+1)*y)| := Finset.abs_sum_le_sum_abs ..
    _ = ∑ m∈Finset.range M,w m*|cosTailErrorProfile (((m:ℝ)+1)*y)| := by
      apply Finset.sum_congr rfl
      intro m _
      rw [abs_mul,abs_of_nonneg (hw m)]
    _ ≤ ∑ m∈Finset.range M,w m*A := by
      apply Finset.sum_le_sum
      intro m _
      by_cases hm : ((m:ℝ)+1)*r ∈ Set.range (Int.cast : ℤ→ℝ)
      · have hq1 : (q:ℝ)≤(m:ℝ)+1 := by exact_mod_cast Nat.le_of_dvd (Nat.succ_pos m) ((hc m).mp hm)
        have hmy : 1≤|((m:ℝ)+1)*y| := by
          rw [abs_mul,abs_of_nonneg (by positivity)]
          exact one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α:=ℝ) m]) hy
        apply mul_le_mul_of_nonneg_left _ (hw m)
        refine (cosTailErrorProfile_far_abs _ hmy).trans ?_
        rw [abs_mul,abs_of_pos (by positivity)]
        exact div_le_div_of_nonneg_left hA0 (by positivity) (mul_le_mul_of_nonneg_right hq1 (abs_nonneg _))
      · dsimp [w,centerProfileWeight]
        rw [if_neg hm,zero_mul,zero_mul]
    _ = (∑ m∈Finset.range M,w m)*A := by rw [Finset.sum_mul]
    _ ≤ ((2*Real.pi/9)/(q:ℝ)^2)*A :=
      mul_le_mul_of_nonneg_right (((centerProfileWeight_summable r).sum_le_tsum _ (fun m _ => hw m)).trans
        (resonant_centerWeight_sum_bound r q hq hc)) hA

#print axioms cosTailErrorProfile_dilated_small_abs
#print axioms cosTailErrorProfile_far_abs
#print axioms resonant_prefixProfile_small_abs
#print axioms resonant_prefixProfile_far_abs
end SineSquareTail

/- SPDX-License-Identifier: MIT -/

set_option warningAsError true
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace SineSquareTail
open Stein61Rate

/-- Exact denominator-weighted linear-integrand estimates; powers of |y| are integrable at 0. -/
theorem resonant_prefixProfile_small_fractional (p : ℝ) (hp : 1<p) (r y : ℝ) (q M : ℕ)
    (hq : 0<q) (hy : y≠0) (hy1 : |y|≤1)
    (hc : ∀m : ℕ, ((m:ℝ)+1)*r ∈ Set.range (Int.cast : ℤ→ℝ) ↔ q ∣ m+1) :
    |centeredPrefixProfile M r y|^(p-1) ≤
      (((2*Real.pi/9)/(q:ℝ)^2)*(logSinRateConst+2*p))^(p-1)*|y|^(-(p-1)/(2*p)) := by
  have hp0 : 0<p := by linarith
  have hA0 : 0≤logSinRateConst+2*p := by linarith [logSinRateConst_nonneg]
  have h := Real.rpow_le_rpow (abs_nonneg _) (resonant_prefixProfile_small_abs p hp r y q M hq hy hy1 hc)
    (show 0≤p-1 by linarith)
  rw [← mul_assoc,Real.mul_rpow (by positivity) (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg _),show (-1/(2*p))*(p-1)=-(p-1)/(2*p) by ring] at h
  exact h

theorem resonant_prefixProfile_far_fractional (p : ℝ) (hp : 1<p) (r y : ℝ) (q M : ℕ)
    (hq : 0<q) (hy : 1≤|y|)
    (hc : ∀m : ℕ, ((m:ℝ)+1)*r ∈ Set.range (Int.cast : ℤ→ℝ) ↔ q ∣ m+1) :
    |centeredPrefixProfile M r y|^(p-1) ≤
      (((2*Real.pi/9)*(logSinRateConst+2))/(q:ℝ)^3)^(p-1)*|y|^(1-p) := by
  have hq0 : 0<(q:ℝ) := by exact_mod_cast hq
  have hy0 : 0 < |y| := by linarith
  have hA0 : 0≤logSinRateConst+2 := by linarith [logSinRateConst_nonneg]
  have h := Real.rpow_le_rpow (abs_nonneg _) (resonant_prefixProfile_far_abs r y q M hq hy hc)
    (show 0≤p-1 by linarith)
  rw [show (2*Real.pi/9)/(q:ℝ)^2*((logSinRateConst+2)/((q:ℝ)*|y|))=
    ((2*Real.pi/9)*(logSinRateConst+2))/(q:ℝ)^3*|y|⁻¹ by field_simp,
    Real.mul_rpow (by positivity) (by positivity),← Real.rpow_neg_one,← Real.rpow_mul hy0.le,
    show (-1:ℝ)*(p-1)=1-p by ring] at h
  exact h

/-- First spatial moment envelope for the test-displacement term. -/
theorem resonant_prefixProfile_small_firstmoment (p : ℝ) (hp : 1<p) (r y : ℝ) (q M : ℕ)
    (hq : 0<q) (hy : y≠0) (hy1 : |y|≤1)
    (hc : ∀m : ℕ, ((m:ℝ)+1)*r ∈ Set.range (Int.cast : ℤ→ℝ) ↔ q ∣ m+1) :
    |y| * |centeredPrefixProfile M r y|^p ≤
      (((2*Real.pi/9)/(q:ℝ)^2)*(logSinRateConst+2*p))^p*|y|^(1/2:ℝ) := by
  have hp0 : 0<p := by linarith
  have hy0 := abs_pos.mpr hy
  have hA0 : 0≤logSinRateConst+2*p := by linarith [logSinRateConst_nonneg]
  have h := Real.rpow_le_rpow (abs_nonneg _) (resonant_prefixProfile_small_abs p hp r y q M hq hy hy1 hc) hp0.le
  rw [← mul_assoc,Real.mul_rpow (by positivity) (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg _),show (-1/(2*p))*p=-(1/2:ℝ) by field_simp] at h
  refine (mul_le_mul_of_nonneg_left h hy0.le).trans_eq ?_
  calc
    _ = (((2*Real.pi/9)/(q:ℝ)^2)*(logSinRateConst+2*p))^p*(|y| * |y|^(-(1/2):ℝ)) := by ring
    _ = _ := by
      congr 1
      calc
        _ = |y|^(1:ℝ)*|y|^(-(1/2):ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hy0];congr 1;ring

theorem resonant_prefixProfile_far_firstmoment (p : ℝ) (hp : 1<p) (r y : ℝ) (q M : ℕ)
    (hq : 0<q) (hy : 1≤|y|)
    (hc : ∀m : ℕ, ((m:ℝ)+1)*r ∈ Set.range (Int.cast : ℤ→ℝ) ↔ q ∣ m+1) :
    |y| * |centeredPrefixProfile M r y|^p ≤
      (((2*Real.pi/9)*(logSinRateConst+2))/(q:ℝ)^3)^p*|y|^(1-p) := by
  have hq0 : 0<(q:ℝ) := by exact_mod_cast hq
  have hy0 : 0 < |y| := by linarith
  have hA0 : 0≤logSinRateConst+2 := by linarith [logSinRateConst_nonneg]
  have h := Real.rpow_le_rpow (abs_nonneg _) (resonant_prefixProfile_far_abs r y q M hq hy hc) (by linarith : 0≤p)
  rw [show (2*Real.pi/9)/(q:ℝ)^2*((logSinRateConst+2)/((q:ℝ)*|y|))=
    ((2*Real.pi/9)*(logSinRateConst+2))/(q:ℝ)^3*|y|⁻¹ by field_simp,
    Real.mul_rpow (by positivity) (by positivity),← Real.rpow_neg_one,← Real.rpow_mul hy0.le,
    show (-1:ℝ)*p=-p by ring] at h
  refine (mul_le_mul_of_nonneg_left h hy0.le).trans_eq ?_
  calc
    _ = (((2*Real.pi/9)*(logSinRateConst+2))/(q:ℝ)^3)^p*(|y| * |y|^(-p)) := by ring
    _ = _ := by
      congr 1
      calc
        _ = |y|^(1:ℝ)*|y|^(-p) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hy0];congr 1

#print axioms resonant_prefixProfile_small_fractional
#print axioms resonant_prefixProfile_far_fractional
#print axioms resonant_prefixProfile_small_firstmoment
#print axioms resonant_prefixProfile_far_firstmoment
end SineSquareTail

/- SPDX-License-Identifier: MIT -/

set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace SineSquareTail

/-- Two-term even envelope: distinct denominator-specific coefficients near
the center and in the far field. -/
def splitPowerEnvelope (A B s p y : ℝ) : ℝ :=
  if |y|≤1 then A*|y|^s else B*|y|^(1-p)

theorem splitPowerEnvelope_even (A B s p : ℝ) : Function.Even (splitPowerEnvelope A B s p) := by
  intro y
  simp [splitPowerEnvelope]

theorem splitPowerEnvelope_nonneg (A B s p y : ℝ) (hA : 0≤A) (hB : 0≤B) :
    0≤ splitPowerEnvelope A B s p y := by
  unfold splitPowerEnvelope
  split_ifs <;> positivity

theorem splitPowerEnvelope_integrableOn (A B s p R : ℝ) (hs : -1<s) (hR : 1≤R) :
    IntegrableOn (splitPowerEnvelope A B s p) (Icc (-R) R) volume := by
  have h1 : IntegrableOn (fun y : ℝ => A*y^s) (Icc 0 1) volume := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1
    exact (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=1) hs).const_mul A
  have h1' : IntegrableOn (splitPowerEnvelope A B s p) (Icc 0 1) volume := by
    apply h1.congr_fun _ measurableSet_Icc
    intro y hy
    simp [splitPowerEnvelope,abs_of_nonneg hy.1,hy.2]
  have h2 : IntegrableOn (fun y : ℝ => B*y^(1-p)) (Icc 1 R) volume := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hR).1
    apply IntervalIntegrable.const_mul
    apply intervalIntegral.intervalIntegrable_rpow
    right
    rw [Set.uIcc_of_le hR]
    intro h
    linarith [h.1]
  have h2' : IntegrableOn (splitPowerEnvelope A B s p) (Ioc 1 R) volume := by
    apply (h2.mono_set Ioc_subset_Icc_self).congr_fun _ measurableSet_Ioc
    intro y hy
    have hy0 : 0<y := zero_lt_one.trans hy.1
    unfold splitPowerEnvelope
    rw [abs_of_pos hy0,if_neg (not_le_of_gt hy.1)]
  have hu : Icc (0:ℝ) 1 ∪ Ioc 1 R=Icc 0 R := by
    ext y
    simp only [mem_union,mem_Icc,mem_Ioc]
    constructor <;> intro h
    · rcases h with h|h <;> constructor <;> linarith
    · by_cases hy : y≤1
      · exact Or.inl ⟨h.1,hy⟩
      · exact Or.inr ⟨lt_of_not_ge hy,h.2⟩
  have hpos : IntegrableOn (splitPowerEnvelope A B s p) (Icc 0 R) volume := by
    rw [← hu]
    exact h1'.union h2'
  have hneg := hpos.comp_neg
  rw [Set.neg_Icc,neg_zero] at hneg
  rw [funext (splitPowerEnvelope_even A B s p)] at hneg
  have he : Icc (-R) (0:ℝ) ∪ Icc 0 R= Icc (-R) R := by
    ext y
    simp only [mem_union,mem_Icc]
    constructor <;> intro h
    · rcases h with h|h <;> constructor <;> linarith
    · by_cases hy : y≤0
      · exact Or.inl ⟨h.1,hy⟩
      · exact Or.inr ⟨le_of_not_ge hy,h.2⟩
  rw [← he]
  exact hneg.union hpos

/-- Exact local envelope integral, p≠2. For the adaptive windows with R<1
one may compare to R=1 and retain the actual window length separately. -/
theorem splitPowerEnvelope_integral (A B s p R : ℝ) (hs : -1<s) (hp2 : p≠2) (hR : 1≤R) :
    (∫ y in Icc (-R) R,splitPowerEnvelope A B s p y)=
      2*A/(s+1)+2*B*(R^(2-p)-1)/(2-p) := by
  let V := splitPowerEnvelope A B s p
  have hR0 : 0≤R := by linarith
  have hV := splitPowerEnvelope_integrableOn A B s p R hs hR
  have hneg : (∫ y in Ico (-R) 0,V y)=∫ y in Ioc 0 R,V y := by
    rw [← integral_indicator measurableSet_Ico,← integral_indicator measurableSet_Ioc,
      ← integral_neg_eq_self ((Ico (-R) 0).indicator V) volume]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    change (Ico (-R) 0).indicator V (-y)=(Ioc 0 R).indicator V y
    have he : -y∈Ico (-R) 0 ↔ y∈Ioc 0 R := by simp [Set.mem_Ico,Set.mem_Ioc,and_comm]
    by_cases hy : y∈Ioc (0:ℝ) R
    · rw [indicator_of_mem (he.mpr hy),indicator_of_mem hy]
      exact splitPowerEnvelope_even A B s p y
    · rw [indicator_of_notMem (he.not.mpr hy),indicator_of_notMem hy]
  have hu : Ico (-R) (0:ℝ) ∪ Icc 0 R=Icc (-R) R := by
    ext x
    simp only [Set.mem_union,Set.mem_Ico,Set.mem_Icc]
    constructor <;> intro h
    · rcases h with h|h <;> constructor <;> linarith
    · by_cases hx : x<0
      · exact Or.inl ⟨h.1,hx⟩
      · exact Or.inr ⟨le_of_not_gt hx,h.2⟩
  have hd : Disjoint (Ico (-R) (0:ℝ)) (Icc 0 R) := Set.disjoint_left.mpr (fun _ h1 h2 => (not_lt_of_ge h2.1) h1.2)
  change (∫ y in Icc (-R) R,V y)=_
  rw [← hu,setIntegral_union hd measurableSet_Icc
    (hV.mono_set (by intro x hx;exact ⟨hx.1,le_trans hx.2.le hR0⟩))
    (hV.mono_set (by intro x hx;exact ⟨by linarith [hx.1],hx.2⟩)),hneg,
    ← integral_Icc_eq_integral_Ioc]
  have he : Icc (0:ℝ) 1 ∪ Ioc 1 R=Icc 0 R := by
    ext y
    simp only [Set.mem_union,Set.mem_Icc,Set.mem_Ioc]
    constructor <;> intro h
    · rcases h with h|h <;> constructor <;> linarith
    · by_cases hy : y≤1
      · exact Or.inl ⟨h.1,hy⟩
      · exact Or.inr ⟨lt_of_not_ge hy,h.2⟩
  have hd' : Disjoint (Icc (0:ℝ) 1) (Ioc 1 R) := Set.disjoint_left.mpr (fun _ h1 h2 => (not_lt_of_ge h1.2) h2.1)
  have hpos : (∫ y in Icc (0:ℝ) R,V y)=A/(s+1)+B*(R^(2-p)-1)/(2-p) := by
    rw [← he,setIntegral_union hd' measurableSet_Ioc
      (hV.mono_set (by intro x hx;exact ⟨by linarith [hx.1],hx.2.trans hR⟩))
      (hV.mono_set (by intro x hx;exact ⟨by linarith [hx.1],hx.2⟩))]
    have hleft : (∫ y in Icc (0:ℝ) 1,V y)=A/(s+1) := by
      rw [show (∫ y in Icc (0:ℝ) 1,V y)=∫ y in Icc (0:ℝ) 1,A*y^s by
        apply setIntegral_congr_fun measurableSet_Icc
        intro y hy
        simp [V,splitPowerEnvelope,abs_of_nonneg hy.1,hy.2]]
      rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl hs),Real.one_rpow,Real.zero_rpow (by linarith : s+1≠0),sub_zero]
      ring
    have hright : (∫ y in Ioc (1:ℝ) R,V y)=B*(R^(2-p)-1)/(2-p) := by
      rw [show (∫ y in Ioc (1:ℝ) R,V y)=∫ y in Ioc (1:ℝ) R,B*y^(1-p) by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro y hy
        have hy0 : 0<y := zero_lt_one.trans hy.1
        dsimp [V,splitPowerEnvelope]
        rw [abs_of_pos hy0,if_neg (not_le_of_gt hy.1)]]
      rw [← intervalIntegral.integral_of_le hR,intervalIntegral.integral_const_mul,
        integral_rpow (Or.inr ⟨by intro hh;apply hp2;linarith,
        by rw [Set.uIcc_of_le hR];intro hh;linarith [hh.1]⟩)]
      rw [Real.one_rpow,show 1-p+1=2-p by ring]
      ring
    rw [hleft,hright]
  rw [hpos]
  ring

/-- Quantitative domination: also handles windows of radius below one by
first choosing a larger comparison radius. -/
theorem integral_le_splitPowerEnvelope (f : ℝ→ℝ) (hf : Measurable f)
    (A B s p R : ℝ) (hs : -1<s) (hp2 : p≠2) (hR : 1≤R) (_hA : 0≤A) (_hB : 0≤B)
    (h : ∀ᵐ y ∂(volume.restrict (Icc (-R) R)), |f y|≤ splitPowerEnvelope A B s p y) :
    (∫ y in Icc (-R) R,f y)≤2*A/(s+1)+2*B*(R^(2-p)-1)/(2-p) := by
  have hG := splitPowerEnvelope_integrableOn A B s p R hs hR
  have hI := hG.mono' hf.aestronglyMeasurable (by simpa [Real.norm_eq_abs] using h)
  rw [← splitPowerEnvelope_integral A B s p R hs hp2 hR]
  exact integral_mono_ae hI hG (h.mono fun y hy => (le_abs_self _).trans hy)

theorem integral_le_splitPowerEnvelope_smaller (f : ℝ→ℝ) (hf : Measurable f)
    (A B s p R T : ℝ) (hs : -1<s) (hp2 : p≠2) (hT : 1≤T) (hRT : R≤T)
    (hA : 0≤A) (hB : 0≤B) (hn : ∀ y, 0≤f y)
    (h : ∀ᵐ y ∂(volume.restrict (Icc (-T) T)), |f y|≤ splitPowerEnvelope A B s p y) :
    (∫ y in Icc (-R) R,f y)≤2*A/(s+1)+2*B*(T^(2-p)-1)/(2-p) := by
  have hG := splitPowerEnvelope_integrableOn A B s p T hs hT
  have hI := hG.mono' hf.aestronglyMeasurable (by simpa [Real.norm_eq_abs] using h)
  refine (setIntegral_mono_set hI (Eventually.of_forall hn) (Eventually.of_forall ?_)).trans
    (integral_le_splitPowerEnvelope f hf A B s p T hs hp2 hT hA hB h)
  intro y hy
  exact ⟨by linarith [hy.1],hy.2.trans hRT⟩

#print axioms integral_le_splitPowerEnvelope_smaller
#print axioms splitPowerEnvelope_integrableOn
#print axioms splitPowerEnvelope_integral
#print axioms integral_le_splitPowerEnvelope
end SineSquareTail

/- SPDX-License-Identifier: MIT -/


set_option warningAsError true
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace SineSquareTail
open Stein61Rate

theorem localLpEnvelope_neg_half_integral_weighted (p R : ℝ) :
    (∫ y in Iio (-R), localLpEnvelope p y) = ∫ y in Ioi R, localLpEnvelope p y := by
  rw [← integral_indicator measurableSet_Iio,← integral_indicator measurableSet_Ioi,
    ← integral_neg_eq_self ((Iio (-R)).indicator (localLpEnvelope p)) volume]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change (Iio (-R)).indicator (localLpEnvelope p) (-y) = (Ioi R).indicator (localLpEnvelope p) y
  by_cases h : R<y
  · rw [indicator_of_mem (show -y∈Iio (-R) from neg_lt_neg h),
      indicator_of_mem (show y∈Ioi R from h),localLpEnvelope_even p y]
  · rw [indicator_of_notMem (show -y∉Iio (-R) from fun hh => h (neg_lt_neg_iff.mp hh)),
      indicator_of_notMem (show y∉Ioi R from h)]

theorem localLpEnvelope_pos_tail_integral_weighted (p R : ℝ) (hp : 1<p) (hR : 1≤R) :
    (∫ y in Ioi R, localLpEnvelope p y) = R^(1-p)/(p-1) := by
  have hR0 : 0<R := by linarith
  rw [show (∫ y in Ioi R, localLpEnvelope p y) = ∫ y in Ioi R, y^(-p) by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy1 : 1<y := hR.trans_lt hy
    unfold localLpEnvelope
    rw [abs_of_pos (by linarith),if_neg (not_le_of_gt hy1)]]
  rw [integral_Ioi_rpow_of_lt (by linarith : -p< -1) hR0]
  rw [show -p+1=1-p by ring]
  field_simp [show p-1≠0 by linarith,show 1-p≠0 by linarith]
  ring

theorem localLpEnvelope_tail_integral_weighted (p R : ℝ) (hp : 1<p) (hR : 1≤R) :
    (∫ y in (Icc (-R) R)ᶜ, localLpEnvelope p y) = 2*R^(1-p)/(p-1) := by
  have he : (Icc (-R) R)ᶜ=Iio (-R) ∪ Ioi R := by
    ext x
    simp only [mem_compl_iff,mem_Icc,mem_union,mem_Iio,mem_Ioi,not_and_or,not_le]
  have hd : Disjoint (Iio (-R)) (Ioi R) := Set.disjoint_left.mpr (by
    intro x hx hx'
    exact (not_lt_of_ge (show -R≤R by linarith)) (hx'.trans hx))
  rw [he,setIntegral_union hd measurableSet_Ioi (localLpEnvelope_integrable p hp).integrableOn
    (localLpEnvelope_integrable p hp).integrableOn,localLpEnvelope_neg_half_integral_weighted,
    localLpEnvelope_pos_tail_integral_weighted p R hp hR]
  ring



/-- Actual finite local profile is measurable; no evaluation at the
singular point y=0 is needed for integral comparisons. -/
theorem centeredPrefixProfile_measurable (M : ℕ) (r : ℝ) :
    Measurable (centeredPrefixProfile M r) := by
  rw [show centeredPrefixProfile M r=fun y =>
    -(∑ m∈Finset.range M,centerProfileWeight r m*cosTailErrorProfile (((m:ℝ)+1)*y)) by
    funext y;exact prefix_profile_eq_weighted M r y]
  apply Measurable.neg
  apply Finset.measurable_sum
  intro m _
  exact measurable_const.mul (cosTailErrorProfile_measurable.comp (measurable_const.mul measurable_id))

/-- Denominator-weighted linear term in the adaptive finite-window rate,
for arbitrary (including sub-unit) positive rescaled radius R. -/
theorem resonant_prefixProfile_fractional_integral (p : ℝ) (hp : 1<p) (hp2 : p≠2)
    (r R : ℝ) (q M : ℕ) (hq : 0<q)
    (hc : ∀m : ℕ, ((m:ℝ)+1)*r ∈ Set.range (Int.cast : ℤ→ℝ) ↔ q ∣ m+1) :
    let A := ((2*Real.pi/9)/(q:ℝ)^2)*(logSinRateConst+2*p)
    let B := ((2*Real.pi/9)*(logSinRateConst+2))/(q:ℝ)^3
    let T := max 1 R
    (∫ y in Icc (-R) R,|centeredPrefixProfile M r y|^(p-1))≤
      4*p*A^(p-1)/(p+1)+2*B^(p-1)*(T^(2-p)-1)/(2-p) := by
  dsimp only
  let A := ((2*Real.pi/9)/(q:ℝ)^2)*(logSinRateConst+2*p)
  let B := ((2*Real.pi/9)*(logSinRateConst+2))/(q:ℝ)^3
  let T := max 1 R
  let f := fun y : ℝ => |centeredPrefixProfile M r y|^(p-1)
  have hp0 : 0<p := by linarith
  have hA0 : 0≤logSinRateConst+2*p := by linarith [logSinRateConst_nonneg]
  have hB0 : 0≤logSinRateConst+2 := by linarith [logSinRateConst_nonneg]
  have hA : 0≤A := by dsimp [A];positivity
  have hB : 0≤B := by dsimp [B];positivity
  have hm := centeredPrefixProfile_measurable M r
  have hf : Measurable f := by dsimp [f];fun_prop
  have hs : -1< -(p-1)/(2*p) := by
    apply (lt_div_iff₀ (by positivity)).2
    linarith
  have hzero : ∀ᵐ y : ℝ ∂volume,y≠0 := by rw [ae_iff];simp
  have h : ∀ᵐ y ∂(volume.restrict (Icc (-T) T)),
      |f y|≤ splitPowerEnvelope (A^(p-1)) (B^(p-1)) (-(p-1)/(2*p)) p y := by
    filter_upwards [(ae_mono Measure.restrict_le_self) hzero] with y hy
    dsimp [f]
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    unfold splitPowerEnvelope
    split_ifs with hy1
    · exact resonant_prefixProfile_small_fractional p hp r y q M hq hy hy1 hc
    · exact resonant_prefixProfile_far_fractional p hp r y q M hq (le_of_not_ge hy1) hc
  have hb := integral_le_splitPowerEnvelope_smaller f hf (A^(p-1)) (B^(p-1))
    (-(p-1)/(2*p)) p R T hs hp2 (le_max_left ..) (le_max_right ..)
    (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _) (fun y => Real.rpow_nonneg (abs_nonneg _) _) h
  change (∫ y in Icc (-R) R,f y)≤4*p*A^(p-1)/(p+1)+2*B^(p-1)*(T^(2-p)-1)/(2-p)
  refine hb.trans_eq ?_
  rw [show -(p-1)/(2*p)+1=(p+1)/(2*p) by field_simp;ring]
  field_simp [hp0.ne',show p+1≠0 by linarith];ring

/-- Denominator-weighted first spatial moment for the Lipschitz
test-displacement estimate. -/
theorem resonant_prefixProfile_firstmoment_integral (p : ℝ) (hp : 1<p) (hp2 : p≠2)
    (r R : ℝ) (q M : ℕ) (hq : 0<q)
    (hc : ∀m : ℕ, ((m:ℝ)+1)*r ∈ Set.range (Int.cast : ℤ→ℝ) ↔ q ∣ m+1) :
    let A := ((2*Real.pi/9)/(q:ℝ)^2)*(logSinRateConst+2*p)
    let B := ((2*Real.pi/9)*(logSinRateConst+2))/(q:ℝ)^3
    let T := max 1 R
    (∫ y in Icc (-R) R,|y| * |centeredPrefixProfile M r y|^p)≤
      4*A^p/3+2*B^p*(T^(2-p)-1)/(2-p) := by
  dsimp only
  let A := ((2*Real.pi/9)/(q:ℝ)^2)*(logSinRateConst+2*p)
  let B := ((2*Real.pi/9)*(logSinRateConst+2))/(q:ℝ)^3
  let T := max 1 R
  let f := fun y : ℝ => |y| * |centeredPrefixProfile M r y|^p
  have hA0 : 0≤logSinRateConst+2*p := by linarith [logSinRateConst_nonneg]
  have hB0 : 0≤logSinRateConst+2 := by linarith [logSinRateConst_nonneg]
  have hA : 0≤A := by dsimp [A];positivity
  have hB : 0≤B := by dsimp [B];positivity
  have hm := centeredPrefixProfile_measurable M r
  have hf : Measurable f := by dsimp [f];fun_prop
  have hzero : ∀ᵐ y : ℝ ∂volume,y≠0 := by rw [ae_iff];simp
  have h : ∀ᵐ y ∂(volume.restrict (Icc (-T) T)),
      |f y|≤ splitPowerEnvelope (A^p) (B^p) (1/2:ℝ) p y := by
    filter_upwards [(ae_mono Measure.restrict_le_self) hzero] with y hy
    dsimp [f]
    rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))]
    unfold splitPowerEnvelope
    split_ifs with hy1
    · exact resonant_prefixProfile_small_firstmoment p hp r y q M hq hy hy1 hc
    · exact resonant_prefixProfile_far_firstmoment p hp r y q M hq (le_of_not_ge hy1) hc
  have hb := integral_le_splitPowerEnvelope_smaller f hf (A^p) (B^p) (1/2:ℝ) p R T
    (by norm_num) hp2 (le_max_left ..) (le_max_right ..)
    (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _) (fun y => by dsimp [f];positivity) h
  change (∫ y in Icc (-R) R,f y)≤4*A^p/3+2*B^p*(T^(2-p)-1)/(2-p)
  refine hb.trans_eq ?_
  ring

/-- Actual finite-profile omitted large-window tail with denominator q^-3p. -/
theorem resonant_prefixProfile_power_tail (p : ℝ) (hp : 1<p)
    (r R : ℝ) (hR : 1≤R) (q M : ℕ) (hq : 0<q)
    (hc : ∀m : ℕ, ((m:ℝ)+1)*r ∈ Set.range (Int.cast : ℤ→ℝ) ↔ q ∣ m+1) :
    let B := ((2*Real.pi/9)*(logSinRateConst+2))/(q:ℝ)^3
    (∫ y in (Icc (-R) R)ᶜ,|centeredPrefixProfile M r y|^p)≤
      B^p*(2*R^(1-p)/(p-1)) := by
  dsimp only
  let B := ((2*Real.pi/9)*(logSinRateConst+2))/(q:ℝ)^3
  let f := fun y : ℝ => |centeredPrefixProfile M r y|^p
  have hp0 : 0<p := by linarith
  have hq0 : 0<(q:ℝ) := by exact_mod_cast hq
  have hB0 : 0≤logSinRateConst+2 := by linarith [logSinRateConst_nonneg]
  have hB : 0≤B := by dsimp [B];positivity
  have hm := centeredPrefixProfile_measurable M r
  have hf : Measurable f := by dsimp [f];fun_prop
  have hG : IntegrableOn (fun y : ℝ => B^p*localLpEnvelope p y) (Icc (-R) R)ᶜ volume :=
    ((localLpEnvelope_integrable p hp).const_mul _).integrableOn
  have h : ∀ᵐ y ∂(volume.restrict ((Icc (-R) R)ᶜ)), |f y|≤B^p*localLpEnvelope p y := by
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with y hy
    have hyR : R< |y| := by
      by_contra! hh
      exact hy ⟨(abs_le.mp hh).1,(abs_le.mp hh).2⟩
    have hy1 : 1≤|y| := hR.trans hyR.le
    have hy0 : 0 < |y| := by linarith
    dsimp [f]
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),localLpEnvelope,if_neg (not_le_of_gt (hR.trans_lt hyR))]
    have hfar := resonant_prefixProfile_far_abs r y q M hq hy1 hc
    have hfar' : |centeredPrefixProfile M r y|≤B*|y|⁻¹ := by
      refine hfar.trans_eq ?_
      dsimp [B]
      field_simp
    have hb := Real.rpow_le_rpow (abs_nonneg _) hfar' hp0.le
    rw [Real.mul_rpow hB (by positivity),← Real.rpow_neg_one,← Real.rpow_mul hy0.le,
      show (-1:ℝ)*p=-p by ring] at hb
    exact hb
  have hI := hG.mono' hf.aestronglyMeasurable (by simpa [Real.norm_eq_abs] using h)
  change (∫ y in (Icc (-R) R)ᶜ,f y)≤B^p*(2*R^(1-p)/(p-1))
  calc
    _ ≤ ∫ y in (Icc (-R) R)ᶜ,B^p*localLpEnvelope p y :=
      integral_mono_ae hI hG (h.mono fun y hy => (le_abs_self _).trans hy)
    _ = _ := by rw [integral_const_mul,localLpEnvelope_tail_integral_weighted p R hp hR]

#print axioms resonant_prefixProfile_power_tail

#print axioms centeredPrefixProfile_measurable
#print axioms resonant_prefixProfile_fractional_integral
#print axioms resonant_prefixProfile_firstmoment_integral
end SineSquareTail

/- SPDX-License-Identifier: MIT -/



set_option warningAsError true
noncomputable section
open Set
namespace SineSquareTail
private theorem local_real_rpow_difference_le {p x y B : ℝ} (hp : 1≤p)
    (hx : x∈Set.Icc 0 B) (hy : y∈Set.Icc 0 B) :
    |x^p-y^p|≤p*B^(p-1)* |x-y| := by
  have hderiv (z : ℝ) : HasDerivAt (fun a : ℝ => a^p) (p*z^(p-1)) z :=
    Real.hasDerivAt_rpow_const (Or.inr hp)
  have hbound (z : ℝ) (hz : z∈Set.Icc 0 B) : ‖deriv (fun a : ℝ => a^p) z‖≤p*B^(p-1) := by
    rw [(hderiv z).deriv,Real.norm_eq_abs,abs_of_nonneg (by positivity [hz.1])]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz.1 hz.2 (sub_nonneg.mpr hp)) (by linarith)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (f := fun a : ℝ => a^p) (s := Set.Icc 0 B)
    (fun z _ => (hderiv z).differentiableAt) hbound (convex_Icc 0 B) hy hx
  simpa only [Real.norm_eq_abs] using h

/-- One-sided p-density comparison with the error separated from the
reference profile: no exponent loss from replacing |v|^(p-1) by |v|^p. -/
theorem power_difference_one_sided (p e u v : ℝ) (hp : 1<p) (he : 0≤e)
    (h : |u-v|≤e) :
    |(|u|^p)-(|v|^p)|≤p*2^(p-1)*(e* |v|^(p-1)+e^p) := by
  let V := |v|+e
  have hV : 0≤V := by dsimp [V];positivity
  have huV : |u|≤V := by
    dsimp [V]
    linarith [(abs_abs_sub_abs_le_abs_sub u v).trans h,le_abs_self (|u|-|v|)]
  have hvV : |v|≤V := by dsimp [V];linarith
  have hm := local_real_rpow_difference_le hp.le (show |u|∈Icc 0 V from ⟨abs_nonneg _,huV⟩)
    (show |v|∈Icc 0 V from ⟨abs_nonneg _,hvV⟩)
  have hab : |(|u|)-(|v|)|≤e := (abs_abs_sub_abs_le_abs_sub u v).trans h
  have hq : 0≤p-1 := by linarith
  have hmax : 0≤ max |v| e := (abs_nonneg _).trans (le_max_left ..)
  have hle : V≤2*max |v| e := by
    dsimp [V]
    linarith [le_max_left |v| e,le_max_right |v| e]
  have hpow : V^(p-1)≤2^(p-1)*(|v|^(p-1)+e^(p-1)) := by
    calc
      _ ≤ (2*max |v| e)^(p-1) := Real.rpow_le_rpow hV hle hq
      _ = 2^(p-1)*(max |v| e)^(p-1) := Real.mul_rpow (by norm_num) hmax
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rcases le_total |v| e with hh|hh
        · rw [max_eq_right hh]
          exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
        · rw [max_eq_left hh]
          exact le_add_of_nonneg_right (Real.rpow_nonneg he _)
  have hp0 : 0<p := by linarith
  calc
    _ ≤ p*V^(p-1)*e := hm.trans (mul_le_mul_of_nonneg_left hab (by positivity))
    _ ≤ p*(2^(p-1)*(|v|^(p-1)+e^(p-1)))*e :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hp0.le) he
    _ = _ := by
      have heq : e^(p-1)*e=e^p := by
        calc
          _ = e^(p-1)*e^(1:ℝ) := by rw [Real.rpow_one]
          _ = e^((p-1)+1) := (Real.rpow_add' he (by linarith : (p-1)+1≠0)).symm
          _ = _ := by rw [show (p-1)+1=p by ring]
      rw [show p*(2^(p-1)*(|v|^(p-1)+e^(p-1)))*e=
        p*2^(p-1)*(e* |v|^(p-1)+e^(p-1)*e) by ring,heq]

/-- Pointwise weighted discrepancy with Lipschitz displacement charged only
to the reference profile, not to the approximate density. -/
theorem power_test_difference_one_sided (p e u v a b G L y : ℝ)
    (hp : 1<p) (he : 0≤e) (hG : 0≤G) (_hL : 0≤L)
    (h : |u-v|≤e) (ha : |a|≤G) (hab : |a-b|≤L* |y|) :
    |(a*(|u|^p))-(b*(|v|^p))|≤G*(p*2^(p-1))*(e* |v|^(p-1)+e^p)+L* |y| * |v|^p := by
  have h1 := power_difference_one_sided p e u v hp he h
  have h2 : |a*((|u|^p)-(|v|^p))|≤G*(p*2^(p-1))*(e* |v|^(p-1)+e^p) := by
    rw [abs_mul]
    exact (mul_le_mul ha h1 (abs_nonneg _) hG).trans_eq (by ring)
  have h3 : |(a-b)*(|v|^p)|≤L* |y| * |v|^p := by
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact mul_le_mul_of_nonneg_right hab (by positivity)
  rw [show a*(|u|^p)-b*(|v|^p)=a*((|u|^p)-(|v|^p))+(a-b)*(|v|^p) by ring]
  exact (abs_add_le _ _).trans (add_le_add h2 h3)

#print axioms power_difference_one_sided
#print axioms power_test_difference_one_sided
end SineSquareTail

/- SPDX-License-Identifier: MIT -/


set_option warningAsError true
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace SineSquareTail

/-- Integrate the one-sided weighted density comparison on a rescaled
window. The two reference integrals are exactly the denominator-weighted
fractional and spatial-moment quantities. -/
theorem integral_power_test_difference_one_sided
    (p e G L R : ℝ) (hp : 1<p) (he : 0≤e) (hG : 0≤G) (hL : 0≤L) (hR : 0≤R)
    (f g a b : ℝ→ℝ)
    (hf : IntegrableOn (fun y => a y* |f y|^p) (Icc (-R) R) volume)
    (hg : IntegrableOn (fun y => b y* |g y|^p) (Icc (-R) R) volume)
    (hfrac : IntegrableOn (fun y => |g y|^(p-1)) (Icc (-R) R) volume)
    (hmom : IntegrableOn (fun y => |y| * |g y|^p) (Icc (-R) R) volume)
    (h : ∀ᵐ y ∂(volume.restrict (Icc (-R) R)),
      |f y-g y|≤e ∧ |a y|≤G ∧ |a y-b y|≤L* |y|) :
    |(∫ y in Icc (-R) R,a y* |f y|^p)-(∫ y in Icc (-R) R,b y* |g y|^p)|≤
      G*(p*2^(p-1))*(e*(∫ y in Icc (-R) R,|g y|^(p-1))+2*R*e^p)+
      L*(∫ y in Icc (-R) R,|y| * |g y|^p) := by
  let S := Icc (-R) R
  let F := fun y => a y* |f y|^p
  let H := fun y => b y* |g y|^p
  let U := fun y => |g y|^(p-1)
  let W := fun y => |y| * |g y|^p
  let C := G*(p*2^(p-1))
  have hconst : IntegrableOn (fun _ : ℝ => e^p) S volume :=
    integrableOn_const (by simp [S,Real.volume_Icc])
  have hU : IntegrableOn (fun y => e*U y) S volume := hfrac.const_mul _
  have hA : IntegrableOn (fun y => C*(e*U y+e^p)) S volume := (hU.add hconst).const_mul _
  have hW : IntegrableOn (fun y => L*W y) S volume := hmom.const_mul _
  have hd : IntegrableOn (fun y => |F y-H y|) S volume := by
    change Integrable (fun y => |F y-H y|) (volume.restrict (Icc (-R) R))
    simpa [F,H,Real.norm_eq_abs,Pi.sub_apply] using (hf.sub hg).norm
  have hcmp : ∀ᵐ y ∂(volume.restrict S), |F y-H y|≤C*(e*U y+e^p)+L*W y := by
    filter_upwards [h] with y hy
    exact (power_test_difference_one_sided p e (f y) (g y) (a y) (b y) G L y hp he hG hL hy.1 hy.2.1 hy.2.2).trans_eq (by
      dsimp [C,U,W]
      ring)
  have hconstEval : (∫ _y in S,e^p)=2*R*e^p := by
    rw [integral_const,Measure.real,Measure.restrict_apply_univ]
    simp only [S,Real.volume_Icc,smul_eq_mul]
    rw [ENNReal.toReal_ofReal (by linarith : 0≤R- -R)]
    ring
  change |(∫ y in S,F y)-(∫ y in S,H y)|≤C*(e*(∫ y in S,U y)+2*R*e^p)+L*(∫ y in S,W y)
  rw [← integral_sub hf hg]
  calc
    _ ≤ ∫ y in S,|F y-H y| := by simpa [Pi.sub_apply] using (abs_integral_le_integral_abs (f:=F-H) (μ:=volume.restrict S))
    _ ≤ ∫ y in S,C*(e*U y+e^p)+L*W y := integral_mono_ae hd (hA.add hW) hcmp
    _ = _ := by rw [integral_add hA hW,integral_const_mul,integral_add hU hconst,integral_const_mul,hconstEval,integral_const_mul]

#print axioms integral_power_test_difference_one_sided
end SineSquareTail

/- SPDX-License-Identifier: MIT -/



set_option warningAsError true
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace SineSquareTail
open Stein61Rate

/-- Integrability of all moments used in a finite rescaled local window. -/
theorem centeredPrefixProfile_local_moments_integrable (p : ℝ) (hp : 1<p)
    (M : ℕ) (r R : ℝ) (_hR : 0≤R) :
    Integrable (fun y => |centeredPrefixProfile M r y|^p) ∧
    IntegrableOn (fun y => |centeredPrefixProfile M r y|^(p-1)) (Icc (-R) R) volume ∧
    IntegrableOn (fun y => |y| * |centeredPrefixProfile M r y|^p) (Icc (-R) R) volume := by
  let H := centeredPrefixProfile M r
  have hm : Measurable H := centeredPrefixProfile_measurable M r
  have hzero : ∀ᵐ y : ℝ ∂volume,y≠0 := by rw [ae_iff];simp
  have hG := (localLpEnvelope_integrable p hp).const_mul ((2/Real.pi)^p)
  have hP : Integrable (fun y => |H y|^p) := by
    apply hG.mono'
    · exact (by fun_prop : Measurable (fun y => |H y|^p)).aestronglyMeasurable
    · filter_upwards [hzero] with y hy
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact centeredPrefixProfile_power_bound_uniform M r p y hp hy
  refine ⟨hP,?_,?_⟩
  · have hC : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Icc (-R) R) volume :=
      integrableOn_const (by simp [Real.volume_Icc])
    apply (hC.add hP.integrableOn).mono'
    · exact (by fun_prop : Measurable (fun y => |H y|^(p-1))).aestronglyMeasurable
    · filter_upwards [] with y
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      by_cases hy : |H y|≤1
      · have h := Real.rpow_le_rpow (abs_nonneg _) hy (by linarith : 0≤p-1)
        rw [Real.one_rpow] at h
        exact h.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
      · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hy) (by linarith : p-1≤p)).trans
          (le_add_of_nonneg_left zero_le_one)
  · apply (hP.const_mul R).integrableOn.mono'
    · exact (by fun_prop : Measurable (fun y => |y| * |H y|^p)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr hy) (by positivity)

/-- Actual denominator-weighted local comparison, with only a uniform error
bound and the weighted approximate-density integrability required. The
reference-profile moments are already controlled within this theorem. -/
theorem resonant_prefixProfile_local_test_error
    (p e G L R r : ℝ) (q M : ℕ)
    (hp : 1<p) (hp2 : p≠2) (he : 0≤e) (hG : 0≤G) (hL : 0≤L) (hR : 0≤R) (hq : 0<q)
    (hc : ∀m : ℕ, ((m:ℝ)+1)*r ∈ Set.range (Int.cast : ℤ→ℝ) ↔ q ∣ m+1)
    (f a : ℝ→ℝ) (b : ℝ)
    (hf : IntegrableOn (fun y => a y*(|f y|^p)) (Icc (-R) R) volume)
    (h : ∀ᵐ y ∂(volume.restrict (Icc (-R) R)),
      |f y-centeredPrefixProfile M r y|≤e ∧ |a y|≤G ∧ |a y-b|≤L*|y|) :
    let A := ((2*Real.pi/9)/(q:ℝ)^2)*(logSinRateConst+2*p)
    let B := ((2*Real.pi/9)*(logSinRateConst+2))/(q:ℝ)^3
    let T := max 1 R
    |(∫ y in Icc (-R) R,a y*(|f y|^p))-
      (∫ y in Icc (-R) R,b*(|centeredPrefixProfile M r y|^p))|≤
      G*(p*2^(p-1))*(e*(4*p*A^(p-1)/(p+1)+2*B^(p-1)*(T^(2-p)-1)/(2-p))+2*R*e^p)+
      L*(4*A^p/3+2*B^p*(T^(2-p)-1)/(2-p)) := by
  dsimp only
  let H := centeredPrefixProfile M r
  have hmom := centeredPrefixProfile_local_moments_integrable p hp M r R hR
  have hg : IntegrableOn (fun y => b*(|H y|^p)) (Icc (-R) R) volume := (hmom.1.const_mul b).integrableOn
  have hp0 : 0<p := by linarith
  have hc0 : 0≤G*(p*2^(p-1)) := by positivity
  have hb := integral_power_test_difference_one_sided p e G L R hp he hG hL hR f H a (fun _=> b)
    hf hg hmom.2.1 hmom.2.2 h
  have hfrac := resonant_prefixProfile_fractional_integral p hp hp2 r R q M hq hc
  have hspat := resonant_prefixProfile_firstmoment_integral p hp hp2 r R q M hq hc
  exact hb.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hfrac he) le_rfl) hc0) (mul_le_mul_of_nonneg_left hspat hL))

#print axioms centeredPrefixProfile_local_moments_integrable
#print axioms resonant_prefixProfile_local_test_error
end SineSquareTail

/- SPDX-License-Identifier: MIT -/


set_option warningAsError true
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace SineSquareTail

/-- Integrability of the actual finite weighted approximation in the
rescaled coordinate. -/
theorem centeredErrorPrefix_rescaled_test_integrableOn
    (n M : ℕ) (hn : 2≤n) (p : ℝ) (hp : 1<p) (r R : ℝ) (hR : 0≤R)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (G : ℝ) (hG : 0≤G) (hb : ∀ x, |ψ x|≤G) :
    IntegrableOn (fun y => ψ (r+y/(n:ℝ))*(|centeredErrorPrefix n M (r+y/(n:ℝ))|^p))
      (Icc (-R) R) volume := by
  let F := fun x => ψ x*(|centeredErrorPrefix n M x|^p)
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hab : r-R/(n:ℝ)≤r+R/(n:ℝ) := by linarith [div_nonneg hR hn0.le]
  have hI : IntervalIntegrable F volume (r-R/(n:ℝ)) (r+R/(n:ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
      (centeredErrorPrefix_power_mul_integrableOn n M hn p hp _ _ hab ψ hψ G hG hb)
  have hs := hI.comp_add_left r
  have ht := hs.comp_mul_right (c:=(n:ℝ)⁻¹)
  have hleft : (r-R/(n:ℝ)-r)/(n:ℝ)⁻¹= -R := by field_simp [hn0.ne'];ring
  have hright : (r+R/(n:ℝ)-r)/(n:ℝ)⁻¹=R := by field_simp [hn0.ne'];ring
  rw [hleft,hright] at ht
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -R≤R)).1
  simpa only [F,div_eq_mul_inv] using ht

/-- Exact affine change of variables, including the normalization factor n. -/
theorem centeredErrorPrefix_rescaled_test_integral_eq
    (n M : ℕ) (hn : 0<n) (p r R : ℝ) (hR : 0≤R) (ψ : ℝ→ℝ) :
    (∫ y in Icc (-R) R,ψ (r+y/(n:ℝ))*(|centeredErrorPrefix n M (r+y/(n:ℝ))|^p))=
      (n:ℝ)*(∫ x in Icc (r-R/(n:ℝ)) (r+R/(n:ℝ)),ψ x*(|centeredErrorPrefix n M x|^p)) := by
  let F := fun x => ψ x*(|centeredErrorPrefix n M x|^p)
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hab : r-R/(n:ℝ)≤r+R/(n:ℝ) := by linarith [div_nonneg hR hn0.le]
  change (∫ y in Icc (-R) R,F (r+y/(n:ℝ)))=(n:ℝ)*(∫ x in Icc (r-R/(n:ℝ)) (r+R/(n:ℝ)),F x)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : -R≤R),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  simpa only [add_comm,sub_eq_add_neg,neg_div,smul_eq_mul] using
    (intervalIntegral.integral_comp_div_add (f:=F) (a:=-R) (b:=R) (c:=(n:ℝ)) hn0.ne' r)

/-- Actual finite centered-sine adaptive local comparison; all integrability
and coordinate changes are proved, and the sole analytic error hypothesis
is the uniform/a.e. midpoint/nonresonant difference within that window. -/
theorem centeredErrorPrefix_adaptive_local_test_error
    (n M q : ℕ) (hn : 2≤n) (hq : 0<q)
    (p e G L R r : ℝ) (hp : 1<p) (hp2 : p≠2) (he : 0≤e) (hG : 0≤G) (hL : 0≤L) (hR : 0≤R)
    (hc : ∀m : ℕ, ((m:ℝ)+1)*r ∈ Set.range (Int.cast : ℤ→ℝ) ↔ q ∣ m+1)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (hb : ∀ x, |ψ x|≤G)
    (hLip : ∀ x, |ψ x-ψ r|≤L*|x-r|)
    (hlocal : ∀ᵐ y ∂(volume.restrict (Icc (-R) R)),
      |centeredErrorPrefix n M (r+y/(n:ℝ))-centeredPrefixProfile M r y|≤e) :
    let A := ((2*Real.pi/9)/(q:ℝ)^2)*(Stein61Rate.logSinRateConst+2*p)
    let B := ((2*Real.pi/9)*(Stein61Rate.logSinRateConst+2))/(q:ℝ)^3
    let T := max 1 R
    |(n:ℝ)*(∫ x in Icc (r-R/(n:ℝ)) (r+R/(n:ℝ)),ψ x*(|centeredErrorPrefix n M x|^p))-
      (ψ r)*(∫ y in Icc (-R) R,|centeredPrefixProfile M r y|^p)|≤
      G*(p*2^(p-1))*(e*(4*p*A^(p-1)/(p+1)+2*B^(p-1)*(T^(2-p)-1)/(2-p))+2*R*e^p)+
      (L/(n:ℝ))*(4*A^p/3+2*B^p*(T^(2-p)-1)/(2-p)) := by
  dsimp only
  let f := fun y => centeredErrorPrefix n M (r+y/(n:ℝ))
  let a := fun y => ψ (r+y/(n:ℝ))
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hI := centeredErrorPrefix_rescaled_test_integrableOn n M hn p hp r R hR ψ hψ G hG hb
  have h : ∀ᵐ y ∂(volume.restrict (Icc (-R) R)),
      |f y-centeredPrefixProfile M r y|≤e ∧ |a y|≤G ∧ |a y-ψ r|≤(L/(n:ℝ))*|y| := by
    filter_upwards [hlocal] with y hy
    refine ⟨hy,hb _,?_⟩
    have hl := hLip (r+y/(n:ℝ))
    rw [show r+y/(n:ℝ)-r=y/(n:ℝ) by ring,abs_div,abs_of_pos hn0] at hl
    exact hl.trans_eq (by ring)
  have hloc := resonant_prefixProfile_local_test_error p e G (L/(n:ℝ)) R r q M
    hp hp2 he hG (div_nonneg hL hn0.le) hR hq hc f a (ψ r) hI h
  dsimp only [f,a] at hloc
  rw [centeredErrorPrefix_rescaled_test_integral_eq n M (by omega) p r R hR ψ,integral_const_mul] at hloc
  exact hloc

#print axioms centeredErrorPrefix_rescaled_test_integrableOn
#print axioms centeredErrorPrefix_rescaled_test_integral_eq
#print axioms centeredErrorPrefix_adaptive_local_test_error
end SineSquareTail







/- SPDX-License-Identifier: MIT -/



set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped Interval BigOperators

namespace SineMidpointCell

/-- Mean of the cosine on the centered unit cell (no division by the frequency). -/
def cellAverage (A : ℝ) : ℝ :=
  ∫ x in (-(1/2:ℝ))..(1/2), Real.cos (A*x)

private theorem centered_sin_integral (A : ℝ) :
    (∫ x in (-(1/2:ℝ))..(1/2), Real.sin (A*x)) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := (-(1/2:ℝ))) (b := (1/2:ℝ))
    (fun x => Real.sin (A*x))
  simp only [mul_neg, Real.sin_neg, intervalIntegral.integral_neg, neg_neg] at h
  linarith

theorem cosine_cell_integral (A k : ℝ) :
    (∫ x in (-(1/2:ℝ))..(1/2), Real.cos (A*(k+x))) =
      Real.cos (A*k)*cellAverage A := by
  simp_rw [mul_add, Real.cos_add]
  have h1 : Continuous (fun x : ℝ => Real.cos (A*k)*Real.cos (A*x)) := by fun_prop
  have h2 : Continuous (fun x : ℝ => Real.sin (A*k)*Real.sin (A*x)) := by fun_prop
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    centered_sin_integral, mul_zero, sub_zero, cellAverage]

/-- Compare the weighted oscillatory cell with its midpoint-frequency average.
The constant-gap reciprocal estimate gives a summable error in the cell centers. -/
theorem reciprocal_cosine_cell_error (A k : ℝ) (hk : 1/2 < k) :
    |(∫ x in (-(1/2:ℝ))..(1/2), Real.cos (A*(k+x))/(k+x)) -
      (Real.cos (A*k)/k)*cellAverage A| ≤ 1/(2*k*(k-1/2)) := by
  have hk0 : 0 < k := by linarith
  have hpos : ∀ x ∈ Icc (-(1/2:ℝ)) (1/2), 0 < k+x := by
    intro x hx
    linarith [hx.1]
  have hc : Continuous (fun x : ℝ => Real.cos (A*(k+x))) := by fun_prop
  have hd : Continuous (fun x : ℝ => k+x) := by fun_prop
  have hi1 : IntervalIntegrable (fun x : ℝ => Real.cos (A*(k+x))/(k+x)) volume
      (-(1/2:ℝ)) (1/2) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num)]
    exact hc.continuousOn.div hd.continuousOn (fun x hx => (hpos x hx).ne')
  have hcd : Continuous (fun x : ℝ => Real.cos (A*(k+x))/k) := by fun_prop
  have hi2 : IntervalIntegrable (fun x : ℝ => Real.cos (A*(k+x))/k) volume
      (-(1/2:ℝ)) (1/2) := hcd.intervalIntegrable _ _
  have he : (∫ x in (-(1/2:ℝ))..(1/2), Real.cos (A*(k+x))/k) =
      (Real.cos (A*k)/k)*cellAverage A := by
    rw [intervalIntegral.integral_div, cosine_cell_integral]
    ring
  rw [← he, ← intervalIntegral.integral_sub hi1 hi2, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := 1/(2*k*(k-1/2))) ?_).trans_eq ?_
  · intro x hx
    rw [uIoc_of_le (by norm_num)] at hx
    have hx' : x ∈ Icc (-(1/2:ℝ)) (1/2) := ⟨hx.1.le,hx.2⟩
    have hden : 0 < k+x := hpos x hx'
    have hsub : 0 < k-1/2 := by linarith
    have hmono : k*(k-1/2) ≤ (k+x)*k := by
      nlinarith [mul_nonneg hk0.le (show 0 ≤ x+1/2 by linarith [hx.1])]
    rw [Real.norm_eq_abs, show Real.cos (A*(k+x))/(k+x) - Real.cos (A*(k+x))/k =
      Real.cos (A*(k+x)) * (-x/((k+x)*k)) by (field_simp [hk0.ne',hden.ne']; ring),
      abs_mul, abs_div, abs_neg, abs_of_pos (mul_pos hden hk0)]
    have hxabs : |x| ≤ 1/2 := abs_le.mpr ⟨hx.1.le,hx.2⟩
    calc
      _ ≤ 1*((1/2)/((k+x)*k)) :=
        mul_le_mul (Real.abs_cos_le_one _) (div_le_div_of_nonneg_right hxabs (by positivity))
          (by positivity) (by norm_num)
      _ ≤ 1*((1/2)/(k*(k-1/2))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num)
           (mul_pos hk0 hsub) hmono) (by norm_num)
      _ = _ := by field_simp [hk0.ne',hsub.ne']
  · norm_num

theorem shifted_reciprocal_cosine_cell_error (A k : ℝ) (hk : 1/2 < k) :
    |(∫ x in k-1/2..k+1/2, Real.cos (A*x)/x) -
      (Real.cos (A*k)/k)*cellAverage A| ≤ 1/(2*k*(k-1/2)) := by
  have h := intervalIntegral.integral_comp_add_left (a := (-(1/2:ℝ))) (b := (1/2:ℝ))
    (fun x => Real.cos (A*x)/x) k
  rw [← sub_eq_add_neg] at h
  rw [← h]
  exact reciprocal_cosine_cell_error A k hk

private theorem weighted_cosine_intervalIntegrable (A a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ => Real.cos (A*x)/x) volume a b := by
  have hc : Continuous (fun x : ℝ => Real.cos (A*x)) := by fun_prop
  exact ContinuousOn.intervalIntegrable_of_Icc hab
    (hc.continuousOn.div continuous_id.continuousOn (fun x hx => (ha.trans_le hx.1).ne'))

/-- Sum the signed midpoint-cell errors over any finite run of adjacent cells.
The reciprocal bound is telescoped, leaving O(1/n) uniformly in the frequency. -/
theorem finite_cosine_midpoint_error (A n : ℝ) (hn : 0<n) (j : ℕ) :
    |(∫ x in n+1/2..n+(j:ℝ)+1/2, Real.cos (A*x)/x) -
      (∑ i ∈ Finset.range j, Real.cos (A*(n+(i:ℝ)+1))/(n+(i:ℝ)+1))*cellAverage A|
      ≤ (1/n-1/(n+(j:ℝ)))/2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    let r : ℝ := n+(j:ℝ)
    have hr : 0<r := by dsimp [r]; positivity
    have hk : (1:ℝ)/2<r+1 := by linarith
    have hv : n+1/2≤r+1/2 := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) j]
    have htail : r+1/2≤r+1+1/2 := by linarith
    have hcell := shifted_reciprocal_cosine_cell_error A (r+1) hk
    have heq : r+1-1/2=r+1/2 := by ring
    rw [heq] at hcell
    have hquarter : 1/(2*(r+1)*(r+1/2))≤(1/r-1/(r+1))/2 := by
      calc
        _ ≤ 1/(2*(r+1)*r) := by
          apply one_div_le_one_div_of_le (by positivity)
          have hh := mul_le_mul_of_nonneg_left (show r≤r+1/2 by linarith)
            (show 0≤2*(r+1) by positivity)
          exact hh
        _ = _ := by field_simp [hr.ne',show r+1≠0 by positivity]; ring
    have hs := (intervalIntegral.integral_add_adjacent_intervals
      (weighted_cosine_intervalIntegrable A (n+1/2) (r+1/2) (by positivity) hv)
      (weighted_cosine_intervalIntegrable A (r+1/2) (r+1+1/2) (by positivity) htail)).symm
    rw [Nat.cast_succ, Finset.sum_range_succ, ← add_assoc n (j:ℝ) 1]
    change |(∫ x in n+1/2..r+1+1/2, Real.cos (A*x)/x) -
      ((∑ i ∈ Finset.range j, Real.cos (A*(n+(i:ℝ)+1))/(n+(i:ℝ)+1))+
        Real.cos (A*(r+1))/(r+1))*cellAverage A| ≤ (1/n-1/(r+1))/2
    rw [hs, add_mul]
    let P := ∫ x in n+1/2..r+1/2, Real.cos (A*x)/x
    let Q := ∫ x in r+1/2..r+1+1/2, Real.cos (A*x)/x
    let S := (∑ i ∈ Finset.range j, Real.cos (A*(n+(i:ℝ)+1))/(n+(i:ℝ)+1))*cellAverage A
    let U := (Real.cos (A*(r+1))/(r+1))*cellAverage A
    change |P+Q-(S+U)|≤_
    change |P-S|≤(1/n-1/r)/2 at ih
    change |Q-U|≤_ at hcell
    rw [show P+Q-(S+U)=(P-S)+(Q-U) by ring]
    calc
      _ ≤ |P-S|+|Q-U| := abs_add_le _ _
      _ ≤ (1/n-1/r)/2+(1/r-1/(r+1))/2 := add_le_add ih (hcell.trans hquarter)
      _ = _ := by ring

theorem cellAverage_sub_one_abs_bound (A : ℝ) :
    |1-cellAverage A|≤A^2/24 := by
  have hab : (-(1/2:ℝ))≤(1/2:ℝ) := by norm_num
  have hc : Continuous (fun x : ℝ => Real.cos (A*x)) := by fun_prop
  have hd : Continuous (fun x : ℝ => 1-Real.cos (A*x)) := by fun_prop
  have hp : Continuous (fun x : ℝ => (A^2/2)*x^2) := by fun_prop
  have he : 1-cellAverage A =
      ∫ x in (-(1/2:ℝ))..(1/2), 1-Real.cos (A*x) := by
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _),cellAverage]
    norm_num
  rw [he, abs_of_nonneg (intervalIntegral.integral_nonneg_of_forall hab
    (fun x => sub_nonneg.mpr (Real.cos_le_one _)))]
  refine (intervalIntegral.integral_mono_on hab (hd.intervalIntegrable _ _)
    (hp.intervalIntegrable _ _) (fun x _ => ?_)).trans_eq ?_
  · have h := Real.one_sub_sq_div_two_le_cos (x := A*x)
    nlinarith only [h]
  · rw [intervalIntegral.integral_const_mul, integral_pow]
    ring

open Filter in
/-- Pass the signed midpoint comparison to existing series/integral limits. -/
theorem cosine_midpoint_limit_error (A n T I : ℝ) (hn : 0<n)
    (hT : Tendsto (fun j : ℕ => ∑ i ∈ Finset.range j,
      Real.cos (A*(n+(i:ℝ)+1))/(n+(i:ℝ)+1)) atTop (nhds T))
    (hI : Tendsto (fun j : ℕ => ∫ x in n+1/2..n+(j:ℝ)+1/2, Real.cos (A*x)/x)
      atTop (nhds I)) :
    |I-T|≤1/(2*n)+(A^2/24)*|T| := by
  have hv := (hI.sub (hT.mul_const (cellAverage A))).abs
  have hlim : |I-T*cellAverage A| ≤ 1/(2*n) := by
    apply le_of_tendsto hv
    apply Eventually.of_forall
    intro j
    refine (finite_cosine_midpoint_error A n hn j).trans ?_
    have hp : 0≤1/(n+(j:ℝ)) := by positivity
    rw [show 1/(2*n)=(1/n)/2 by ring]
    linarith
  have hmul := mul_le_mul_of_nonneg_right (cellAverage_sub_one_abs_bound A) (abs_nonneg T)
  calc
    _ = |(I-T*cellAverage A)+(cellAverage A-1)*T| := by congr 1; ring
    _ ≤ |I-T*cellAverage A|+|(cellAverage A-1)*T| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_sub_comm (cellAverage A) 1]
      exact add_le_add hlim hmul

theorem cosine_short_initial_error (A n : ℝ) (hn : 0<n) :
    |∫ x in n..n+1/2, Real.cos (A*x)/x| ≤ 1/(2*n) := by
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=1/n) ?_).trans_eq ?_
  · intro x hx
    rw [uIoc_of_le (by linarith)] at hx
    have hxp : 0<x := hn.trans hx.1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hxp]
    exact (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hxp.le).trans
      (one_div_le_one_div_of_le hn hx.1.le)
  · rw [show n+1/2-n=(1:ℝ)/2 by ring,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    ring

open Filter in
/-- Complete deterministic midpoint error after two signed limits are supplied.
The integral is started at n, and the discrete tail starts at n+1. -/
theorem cosine_tail_limit_error (A n T I : ℝ) (hn : 0<n)
    (hT : Tendsto (fun j : ℕ => ∑ i ∈ Finset.range j,
      Real.cos (A*(n+(i:ℝ)+1))/(n+(i:ℝ)+1)) atTop (nhds T))
    (hI : Tendsto (fun j : ℕ => ∫ x in n..n+(j:ℝ)+1/2, Real.cos (A*x)/x)
      atTop (nhds I)) :
    |I-T|≤1/n+(A^2/24)*|T| := by
  let U : ℝ := ∫ x in n..n+1/2, Real.cos (A*x)/x
  have h' := hI.sub_const U
  have hshift : Tendsto (fun j : ℕ => ∫ x in n+1/2..n+(j:ℝ)+1/2, Real.cos (A*x)/x)
      atTop (nhds (I-U)) := by
    apply h'.congr'
    apply Eventually.of_forall
    intro j
    change (∫ x in n..n+(j:ℝ)+1/2, Real.cos (A*x)/x)-U = _
    have h01 : n≤n+1/2 := by linarith
    have h12 : n+1/2≤n+(j:ℝ)+1/2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (weighted_cosine_intervalIntegrable A n (n+1/2) hn h01)
      (weighted_cosine_intervalIntegrable A (n+1/2) (n+(j:ℝ)+1/2) (by positivity) h12)]
    change U + (∫ x in n+1/2..n+(j:ℝ)+1/2, Real.cos (A*x)/x) - U = _
    ring
  have hctrl := cosine_midpoint_limit_error A n T (I-U) hn hT hshift
  have hU : |U|≤1/(2*n) := cosine_short_initial_error A n hn
  calc
    _ = |(I-U-T)+U| := by congr 1; ring
    _ ≤ |I-U-T|+|U| := abs_add_le _ _
    _ ≤ (1/(2*n)+(A^2/24)*|T|)+1/(2*n) := add_le_add hctrl hU
    _ = _ := by ring

open Filter in
/-- Frequency form with the classical absolute bound for the signed harmonic tail. -/
theorem cosine_tail_limit_error_frequency (t n T I : ℝ) (hn : 0<n)
    (ht : t≠0) (ht' : |t|≤1/2) (hb : |T|≤1/(2* |t| * n))
    (hT : Tendsto (fun j : ℕ => ∑ i ∈ Finset.range j,
      Real.cos ((2*Real.pi*t)*(n+(i:ℝ)+1))/(n+(i:ℝ)+1)) atTop (nhds T))
    (hI : Tendsto (fun j : ℕ => ∫ x in n..n+(j:ℝ)+1/2,
      Real.cos ((2*Real.pi*t)*x)/x) atTop (nhds I)) :
    |I-T|≤(1+Real.pi^2/24)/n := by
  have h := cosine_tail_limit_error (2*Real.pi*t) n T I hn hT hI
  have ht0 : 0 < |t| := abs_pos.mpr ht
  refine h.trans ?_
  calc
    _ ≤ 1/n+((2*Real.pi*t)^2/24)*(1/(2* |t| * n)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by positivity))
    _ = 1/n+(Real.pi^2/(12*n))* |t| := by
      rw [show (2*Real.pi*t)^2=(2*Real.pi* |t|)^2 by simp only [mul_pow, sq_abs] ]
      field_simp [hn.ne', ht0.ne'] ; ring
    _ ≤ 1/n+(Real.pi^2/(12*n))*(1/2) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left ht' (by positivity))
    _ = _ := by ring

#print axioms cosine_tail_limit_error_frequency

#print axioms cosine_short_initial_error
#print axioms cosine_tail_limit_error

#print axioms cellAverage_sub_one_abs_bound
#print axioms cosine_midpoint_limit_error

#print axioms shifted_reciprocal_cosine_cell_error
#print axioms finite_cosine_midpoint_error

#print axioms cosine_cell_integral
#print axioms reciprocal_cosine_cell_error
end SineMidpointCell

/- SPDX-License-Identifier: MIT -/



set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Interval
namespace SineSquareTail
open Stein61 Stein61Rate

/-- Absolutely integrable remainder of the integration-by-parts formula
for the otherwise conditionally convergent cosine tail. -/
def cosineTailRemainder (A x : ℝ) : ℝ := (x^2)⁻¹*(Real.sin (A*x)/A)

def cosineImproperFromOne (A : ℝ) : ℝ :=
  -(Real.sin A/A)+(∫ x in Ioi (1:ℝ),cosineTailRemainder A x)

theorem cosineTailRemainder_integrableOn (A : ℝ) :
    IntegrableOn (cosineTailRemainder A) (Ioi (1:ℝ)) volume := by
  have hI : IntegrableOn (fun x : ℝ => x^(-2:ℝ)) (Ioi (1:ℝ)) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  apply (hI.const_mul |A⁻¹|).mono'
  · exact (by unfold cosineTailRemainder;fun_prop : Measurable (cosineTailRemainder A)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0<x := zero_lt_one.trans hx
    rw [Real.norm_eq_abs,cosineTailRemainder,abs_mul,abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
      div_eq_mul_inv,abs_mul,Real.rpow_neg hx0.le,Real.rpow_two]
    calc
      _ ≤ (x^2)⁻¹*(1*|A⁻¹|) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (A*x)) (abs_nonneg _)) (by positivity)
      _ = _ := by ring

/-- Finite integration by parts, including the boundary at 1. -/
theorem cosine_integral_from_one_parts (A b : ℝ) (hA : A≠0) (hb : 1≤b) :
    (∫ x in (1:ℝ)..b,Real.cos (A*x)/x)=
      b⁻¹*(Real.sin (A*b)/A)-Real.sin A/A+
      (∫ x in (1:ℝ)..b,cosineTailRemainder A x) := by
  have hpos : ∀ x∈uIcc (1:ℝ) b,0<x := by
    intro x hx
    rw [uIcc_of_le hb] at hx
    exact zero_lt_one.trans_le hx.1
  have hu : ContinuousOn (fun x : ℝ => x⁻¹) (uIcc (1:ℝ) b) :=
    continuousOn_id.inv₀ (fun x hx => (hpos x hx).ne')
  have hv : Continuous (fun x : ℝ => Real.sin (A*x)/A) := by fun_prop
  have huu (x : ℝ) (hx : x∈Ioo (min (1:ℝ) b) (max (1:ℝ) b)) :
      HasDerivAt (fun x : ℝ => x⁻¹) (-(x^2)⁻¹) x :=
    hasDerivAt_inv (hpos x (Ioo_subset_Icc_self hx)).ne'
  have hvv (x : ℝ) (_hx : x∈Ioo (min (1:ℝ) b) (max (1:ℝ) b)) :
      HasDerivAt (fun x : ℝ => Real.sin (A*x)/A) (Real.cos (A*x)) x := by
    have h := ((Real.hasDerivAt_sin (A*x)).comp x ((hasDerivAt_id x).const_mul A)).div_const A
    simpa [Function.comp_def,hA] using h
  have hu' : IntervalIntegrable (fun x : ℝ => -(x^2)⁻¹) volume 1 b := by
    apply ContinuousOn.intervalIntegrable
    exact ((continuousOn_id.pow 2).inv₀ (fun x hx => pow_ne_zero 2 (hpos x hx).ne')).neg
  have hv' : IntervalIntegrable (fun x : ℝ => Real.cos (A*x)) volume 1 b :=
    (by fun_prop : Continuous (fun x : ℝ => Real.cos (A*x))).intervalIntegrable _ _
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu hv.continuousOn huu hvv hu' hv'
  have hL : (fun x : ℝ => x⁻¹*Real.cos (A*x))=(fun x => Real.cos (A*x)/x) := by
    funext x
    ring
  have hR : (fun x : ℝ => -(x^2)⁻¹*(Real.sin (A*x)/A))=
      (fun x => -(cosineTailRemainder A x)) := by
    funext x
    unfold cosineTailRemainder
    ring
  rw [hL,hR,intervalIntegral.integral_neg,inv_one,one_mul,mul_one] at h
  linarith

/-- The signed improper cosine integral exists, proved using the
absolutely integrable remainder rather than assuming absolute convergence. -/
theorem cosine_integral_from_one_tendsto (A : ℝ) (hA : A≠0) :
    Tendsto (fun b : ℝ => ∫ x in (1:ℝ)..b,Real.cos (A*x)/x) atTop (𝓝 (cosineImproperFromOne A)) := by
  have hb : Tendsto (fun b : ℝ => b⁻¹*(Real.sin (A*b)/A)) atTop (𝓝 0) := by
    have hh : Tendsto (fun b : ℝ => b⁻¹*|A⁻¹|) atTop (𝓝 0) := by
      simpa using ((tendsto_inv_atTop_zero : Tendsto (fun b : ℝ => b⁻¹) atTop (𝓝 0)).mul_const |A⁻¹|)
    apply squeeze_zero_norm' _ hh
    filter_upwards [eventually_ge_atTop (1:ℝ)] with b hb
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (inv_nonneg.mpr (by linarith : 0≤b)),div_eq_mul_inv,abs_mul]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (A*b)) (abs_nonneg (A⁻¹:ℝ)))
      (by positivity)
  have hR := intervalIntegral_tendsto_integral_Ioi (1:ℝ) (cosineTailRemainder_integrableOn A) tendsto_id
  have h := (hb.sub_const (Real.sin A/A)).add hR
  apply (show Tendsto (fun b : ℝ => b⁻¹*(Real.sin (A*b)/A)-Real.sin A/A+
      (∫ x in (1:ℝ)..b,cosineTailRemainder A x)) atTop (𝓝 (cosineImproperFromOne A)) by
    simpa [cosineImproperFromOne] using h).congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with b hb
  exact (cosine_integral_from_one_parts A b hA hb).symm

/-- Scaling of the finite oscillatory integral. -/
theorem cosine_tail_integral_scale (z n b : ℝ) (hn : 0<n) :
    (∫ x in n..b,Real.cos ((2*Real.pi*(z/n))*x)/x)=
    (∫ x in (1:ℝ)..b/n,Real.cos ((2*Real.pi*z)*x)/x) := by
  have h := intervalIntegral.integral_comp_div (f:=fun x : ℝ => Real.cos ((2*Real.pi*z)*x)/x)
    (a:=n) (b:=b) (c:=n) hn.ne'
  rw [div_self hn.ne'] at h
  have he (x : ℝ) : Real.cos ((2*Real.pi*z)*(x/n))/(x/n)=
      n*(Real.cos ((2*Real.pi*(z/n))*x)/x) := by
    rw [show (2*Real.pi*z)*(x/n)=(2*Real.pi*(z/n))*x by ring]
    rw [div_div_eq_mul_div]
    ring
  simp_rw [he,intervalIntegral.integral_const_mul,smul_eq_mul] at h
  exact mul_left_cancel₀ hn.ne' h

/-- Harmonic tail partial sums tend to minus the actual log-sine error. -/
theorem cosine_discrete_tail_signed_tendsto (n : ℕ) (t : ℝ) (ht : t≠0) (ht1 : |t|≤1/2) :
    Tendsto (fun j : ℕ => ∑ i∈Finset.range j,
      Real.cos ((2*Real.pi*t)*((n:ℝ)+(i:ℝ)+1))/((n:ℝ)+(i:ℝ)+1))
      atTop (𝓝 (-cosTailError n t)) := by
  have ht0 : 0< |t| := abs_pos.mpr ht
  have hcos (k : ℕ) : cosHarmonic k t=cosHarmonic k |t| := by
    unfold cosHarmonic
    apply Finset.sum_congr rfl
    intro i _
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,show 2*Real.pi*(-t)*((i+1:ℕ):ℝ)=-(2*Real.pi*t*((i+1:ℕ):ℝ)) by ring,Real.cos_neg]
  have hs : |Real.sin (Real.pi*t)|=Real.sin (Real.pi*|t|) := by
    have hpos : 0≤Real.sin (Real.pi*|t|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h] at hpos ⊢
      exact abs_of_nonneg hpos
    · rw [abs_of_nonpos h] at hpos ⊢
      rw [mul_neg,Real.sin_neg] at hpos ⊢
      exact abs_of_nonpos (by linarith)
  have hshift : Tendsto (fun j : ℕ => n+j) atTop atTop := by
    exact tendsto_atTop.2 (fun k => by filter_upwards [eventually_ge_atTop k] with j hj;omega)
  have h := ((cosHarmonic_log_limit |t| ht0 ht1).comp hshift).sub_const (cosHarmonic n t)
  have htarg : -Real.log (2*Real.sin (Real.pi*|t|))-cosHarmonic n t = -cosTailError n t := by
    unfold cosTailError
    rw [hs]
    ring
  rw [htarg] at h
  apply h.congr
  intro j
  change cosHarmonic (n+j) |t|-cosHarmonic n t=_
  rw [← hcos (n+j),cosHarmonic,Finset.sum_range_add,cosHarmonic,add_sub_cancel_left]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

theorem cosine_discrete_tail_bound (n : ℕ) (hn : 0<n) (t : ℝ) (ht : t≠0) (ht1 : |t|≤1/2) :
    |-cosTailError n t|≤1/(2*|t| *(n:ℝ)) := by
  have hn0 : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have ht0 := abs_pos.mpr ht
  have he : cosTailError n t=cosTailError n |t| := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,cosTailError_neg]
  have hb := cosHarmonic_logSin_far n |t| ht0 ht1
  have hs : 0≤Real.sin (Real.pi*|t|) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  rw [abs_neg,he,cosTailError,abs_of_nonneg hs]
  exact hb.trans (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (by push_cast;linarith : (n:ℝ)≤((n+1:ℕ):ℝ)) (by positivity)))

/-- Signed midpoint estimate with the actual improper cosine integral,
uniform throughout the nonzero half-cell. -/
theorem cosine_midpoint_signed_improper_error (n : ℕ) (hn : 0<n) (y : ℝ) (hy : y≠0)
    (hcell : |y|/(n:ℝ)≤1/2) :
    |cosineImproperFromOne (2*Real.pi*y)+cosTailError n (y/(n:ℝ))|≤(1+Real.pi^2/24)/(n:ℝ) := by
  have hn0 : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  let t := y/(n:ℝ)
  have ht : t≠0 := div_ne_zero hy hn0.ne'
  have ht1 : |t|≤1/2 := by dsimp [t];rwa [abs_div,abs_of_pos hn0]
  have hA : 2*Real.pi*y≠0 := mul_ne_zero (by positivity : (2*Real.pi:ℝ)≠0) hy
  have hcast : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have htop : Tendsto (fun j : ℕ => ((n:ℝ)+(j:ℝ)+1/2)/(n:ℝ)) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hcast.eventually (eventually_ge_atTop (b*(n:ℝ)))] with j hj
    apply (le_div_iff₀ hn0).2
    linarith
  have hI := (cosine_integral_from_one_tendsto (2*Real.pi*y) hA).comp htop
  have hI' : Tendsto (fun j : ℕ => ∫ x in (n:ℝ)..(n:ℝ)+(j:ℝ)+1/2,Real.cos ((2*Real.pi*t)*x)/x)
      atTop (𝓝 (cosineImproperFromOne (2*Real.pi*y))) := by
    apply hI.congr
    intro j
    exact (cosine_tail_integral_scale y (n:ℝ) ((n:ℝ)+(j:ℝ)+1/2) hn0).symm
  have h := SineMidpointCell.cosine_tail_limit_error_frequency t (n:ℝ) (-cosTailError n t)
    (cosineImproperFromOne (2*Real.pi*y)) hn0 ht ht1
    (cosine_discrete_tail_bound n hn t ht ht1) (cosine_discrete_tail_signed_tendsto n t ht ht1) hI'
  simpa only [sub_neg_eq_add,t] using h

/-- Signed identification of the microscopic kernel and uniform midpoint
comparison, not merely a pointwise limit. -/
theorem cosineImproperFromOne_eq_neg_profile (y : ℝ) (hy : y≠0) :
    cosineImproperFromOne (2*Real.pi*y)= -cosTailErrorProfile y := by
  let A := cosineImproperFromOne (2*Real.pi*y)
  have h := (cosTailError_scaled_tendsto y hy).const_add A
  have hlim : Tendsto (fun n : ℕ => (1+Real.pi^2/24)/(n:ℝ)) atTop (𝓝 0) := by
    have h := ((tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (1+Real.pi^2/24)
    rw [mul_zero] at h
    simpa only [div_eq_mul_inv,Function.comp_apply] using h
  have hydiv : Tendsto (fun n : ℕ => |y|/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hzero : Tendsto (fun n : ℕ => A+cosTailError n (y/(n:ℝ))) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hlim
    filter_upwards [hydiv.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2)),eventually_ge_atTop (1:ℕ)] with n hcell hn
    simpa [Real.norm_eq_abs,A] using cosine_midpoint_signed_improper_error n (by omega) y hy hcell.le
  have he := tendsto_nhds_unique h hzero
  change A+cosTailErrorProfile y=0 at he
  linarith

theorem cosineTailError_uniform_midpoint (n : ℕ) (hn : 0<n) (y : ℝ) (hy : y≠0)
    (hcell : |y|/(n:ℝ)≤1/2) :
    |cosTailError n (y/(n:ℝ))-cosTailErrorProfile y|≤(1+Real.pi^2/24)/(n:ℝ) := by
  have h := cosine_midpoint_signed_improper_error n hn y hy hcell
  rw [cosineImproperFromOne_eq_neg_profile y hy] at h
  simpa only [sub_eq_add_neg,add_comm] using h

#print axioms cosine_integral_from_one_tendsto
#print axioms cosine_discrete_tail_signed_tendsto
#print axioms cosine_midpoint_signed_improper_error
#print axioms cosineImproperFromOne_eq_neg_profile
#print axioms cosineTailError_uniform_midpoint
end SineSquareTail

/- SPDX-License-Identifier: MIT -/

set_option warningAsError true
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global

/-- Inverse gap coefficient for each nonresonant mode of an actual real center. -/
def adaptiveLocalInv (m : ℕ) (r : ℝ) : ℝ := by
  classical
  exact if modeResonant m r then 0 else (circleGap (((m:ℝ)+1)*r))⁻¹

/-- Actual denominator-weighted error multiplier, with a constant-one
dummy term for the total resonant midpoint error. -/
def adaptiveLocalRealD (M : ℕ) (r : ℝ) : ℝ :=
  1+∑ m∈Finset.range M,(4/Real.pi*sineWeight m)*adaptiveLocalInv m r

theorem adaptiveLocalInv_nonneg (m : ℕ) (r : ℝ) : 0≤ adaptiveLocalInv m r := by
  classical
  unfold adaptiveLocalInv
  split_ifs
  · norm_num
  · exact inv_nonneg.mpr (circleGap_bounds _).1

theorem adaptiveLocalRealD_ge_one (M : ℕ) (r : ℝ) : 1≤ adaptiveLocalRealD M r := by
  unfold adaptiveLocalRealD
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun m _ =>
    mul_nonneg (mul_nonneg (by positivity) (sineWeight_nonneg m)) (adaptiveLocalInv_nonneg m r))

/-- Local mode comparison: the signed midpoint estimate controls resonant
modes uniformly, while nonresonant modes retain their individual inverse
gaps. The midpoint hypothesis is exactly the scalar analytic endpoint. -/
theorem adaptiveLocal_mode_error (n m : ℕ) (hn : 0<n) (r y C : ℝ) (hy : y≠0) (hC : 0≤C)
    (hmid : ∀ z : ℝ, z≠0 → |z|/(n:ℝ)≤1/2 →
      |cosTailError n (z/(n:ℝ))-cosTailErrorProfile z|≤C/(n:ℝ))
    (hscale : |((m:ℝ)+1)*y|/(n:ℝ)≤1/2)
    (hgap : ¬modeResonant m r → 0<circleGap (((m:ℝ)+1)*r))
    (hrel : ¬modeResonant m r →
      (7/8:ℝ)*circleGap (((m:ℝ)+1)*r)≤circleGap (((m:ℝ)+1)*(r+y/(n:ℝ)))) :
    |cosTailError n (((m:ℝ)+1)*(r+y/(n:ℝ)))-localModeProfile m r y|≤
      C/(n:ℝ)+(2/(n:ℝ))*adaptiveLocalInv m r := by
  classical
  have hn0 : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  by_cases hr : modeResonant m r
  · have hr' : ((m:ℝ)+1)*r∈Set.range (Int.cast : ℤ→ℝ) := hr
    obtain ⟨k,hk⟩ := hr'
    have hmy : ((m:ℝ)+1)*y≠0 := mul_ne_zero (by positivity) hy
    have hshift : ((m:ℝ)+1)*(r+y/(n:ℝ))=(((m:ℝ)+1)*y)/(n:ℝ)+(k:ℝ) := by
      rw [hk]
      ring
    rw [hshift,cosTailError_add_int,localModeProfile,if_pos (show ((m:ℝ)+1)*r∈Set.range (Int.cast : ℤ→ℝ) from hr),adaptiveLocalInv,if_pos hr,mul_zero,add_zero]
    exact hmid _ hmy hscale
  · let g := circleGap (((m:ℝ)+1)*r)
    have hg : 0<g := hgap hr
    have hc : 0<(7/8:ℝ)*g := mul_pos (by norm_num) hg
    have hf := cosTailError_far_le_inv n hn (((m:ℝ)+1)*(r+y/(n:ℝ))) ((7/8:ℝ)*g) hc (hrel hr)
    rw [localModeProfile,if_neg (show ¬((m:ℝ)+1)*r∈Set.range (Int.cast : ℤ→ℝ) from hr),sub_zero,adaptiveLocalInv,if_neg hr]
    calc
      _ ≤ 1/(((7/8:ℝ)*g)*(n:ℝ)) := hf
      _ = (8/7:ℝ)/(n:ℝ)*g⁻¹ := by field_simp [hn0.ne',hg.ne']
      _ ≤ (2/(n:ℝ))*g⁻¹ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hn0.le) (inv_nonneg.mpr hg.le)
      _ ≤ C/(n:ℝ)+(2/(n:ℝ))*g⁻¹ := le_add_of_nonneg_left (div_nonneg hC hn0.le)

/-- The actual finite centered-sine prefix error is bounded by the
denominator-weighted multiplier divided by n; no cutoff-size factor. -/
theorem adaptiveLocal_prefix_error (n M : ℕ) (hn : 0<n) (r y C : ℝ) (hy : y≠0) (hC : 0≤C)
    (hmid : ∀ z : ℝ, z≠0 → |z|/(n:ℝ)≤1/2 →
      |cosTailError n (z/(n:ℝ))-cosTailErrorProfile z|≤C/(n:ℝ))
    (hscale : ∀ m<M,|((m:ℝ)+1)*y|/(n:ℝ)≤1/2)
    (hgap : ∀ m<M,¬modeResonant m r → 0<circleGap (((m:ℝ)+1)*r))
    (hrel : ∀ m<M,¬modeResonant m r →
      (7/8:ℝ)*circleGap (((m:ℝ)+1)*r)≤circleGap (((m:ℝ)+1)*(r+y/(n:ℝ)))) :
    |centeredErrorPrefix n M (r+y/(n:ℝ))-centeredPrefixProfile M r y|≤
      ((2/Real.pi)*C+2)/(n:ℝ)*adaptiveLocalRealD M r := by
  classical
  have hn0 : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  let d := fun m : ℕ => cosTailError n (((m:ℝ)+1)*(r+y/(n:ℝ)))-localModeProfile m r y
  let W := fun m : ℕ => (4/Real.pi)*sineWeight m
  let B := ∑ m∈Finset.range M,W m*adaptiveLocalInv m r
  have hW (m : ℕ) : 0≤W m := mul_nonneg (by positivity) (sineWeight_nonneg m)
  have hB : 0≤B := Finset.sum_nonneg fun m _ => mul_nonneg (hW m) (adaptiveLocalInv_nonneg m r)
  have htotal : (∑ m∈Finset.range M,W m)≤2/Real.pi := by
    dsimp [W]
    rw [← Finset.mul_sum]
    have h := summable_sineWeight.sum_le_tsum (Finset.range M) (fun m _ => sineWeight_nonneg m)
    rw [tsum_sineWeight_eq_half] at h
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0≤4/Real.pi)).trans_eq (by ring)
  have hE : centeredErrorPrefix n M (r+y/(n:ℝ))-centeredPrefixProfile M r y= -(∑ m∈Finset.range M,W m*d m) := by
    unfold centeredErrorPrefix centeredPrefixProfile
    rw [← mul_sub,← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    change (-(4/Real.pi))*(∑ m∈Finset.range M,sineWeight m*d m)=_
    rw [Finset.mul_sum]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro m _
    dsimp [W]
    ring
  rw [hE,abs_neg]
  calc
    _ ≤ ∑ m∈Finset.range M,|W m*d m| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.range M) (fun m => W m*d m)
    _ ≤ ∑ m∈Finset.range M,W m*(C/(n:ℝ)+(2/(n:ℝ))*adaptiveLocalInv m r) := by
      apply Finset.sum_le_sum
      intro m hm
      rw [abs_mul,abs_of_nonneg (hW m)]
      apply mul_le_mul_of_nonneg_left _ (hW m)
      exact adaptiveLocal_mode_error n m hn r y C hy hC hmid (hscale m (Finset.mem_range.mp hm))
        (hgap m (Finset.mem_range.mp hm)) (hrel m (Finset.mem_range.mp hm))
    _ = (∑ m∈Finset.range M,W m)*(C/(n:ℝ))+(2/(n:ℝ))*B := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib,Finset.sum_mul]
      congr 1
      dsimp [B]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      ring
    _ ≤ (2/Real.pi)*(C/(n:ℝ))+(2/(n:ℝ))*B :=
      add_le_add (mul_le_mul_of_nonneg_right htotal (div_nonneg hC hn0.le)) le_rfl
    _ = ((2/Real.pi)*C+2*B)/(n:ℝ) := by ring
    _ ≤ (((2/Real.pi)*C+2)*(1+B))/(n:ℝ) := by
      apply div_le_div_of_nonneg_right _ hn0.le
      have hA : 0≤(2/Real.pi)*C := by positivity
      nlinarith [mul_nonneg hA hB]
    _ = _ := by dsimp [adaptiveLocalRealD,B,W];ring

#print axioms adaptiveLocal_mode_error
#print axioms adaptiveLocal_prefix_error
end SineSquareTail

/- SPDX-License-Identifier: MIT -/


set_option warningAsError true
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global

/-- Actual rational adaptive windows satisfy the geometric hypotheses of
the weighted local error estimate. -/
theorem adaptiveRationalWindow_local_error (n M : ℕ) (hn : 0<n) (hM : 0<M)
    (r : RationalCyclePoint) (y C : ℝ) (hy : y≠0) (hC : 0≤C)
    (hw : |y|≤(n:ℝ)*adaptiveRadius M r.1.den)
    (hmid : ∀ z : ℝ, z≠0 → |z|/(n:ℝ)≤1/2 →
      |cosTailError n (z/(n:ℝ))-cosTailErrorProfile z|≤C/(n:ℝ)) :
    |centeredErrorPrefix n M (rationalCycleReal r+y/(n:ℝ))-
      centeredPrefixProfile M (rationalCycleReal r) y|≤
      ((2/Real.pi)*C+2)/(n:ℝ)*adaptiveLocalRealD M (rationalCycleReal r) := by
  have hn0 : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hq0 : 0<(r.1.den:ℝ) := by exact_mod_cast Rat.den_pos r.1
  have hq1 : (1:ℝ)≤(r.1.den:ℝ) := by exact_mod_cast Rat.den_pos r.1
  have ht : |y/(n:ℝ)|≤ adaptiveRadius M r.1.den := by
    rw [abs_div,abs_of_pos hn0]
    exact (div_le_iff₀ hn0).2 (by simpa only [mul_comm] using hw)
  apply adaptiveLocal_prefix_error n M hn (rationalCycleReal r) y C hy hC hmid
  · intro m hm
    have hm0 : 0≤(m:ℝ)+1 := by positivity
    have h1 := adaptiveRadius_mode hM (Rat.den_pos r.1) (Nat.succ_le_of_lt hm)
    have h2 : 1/(8*(r.1.den:ℝ))≤(1/2:ℝ) := (div_le_iff₀ (by positivity)).2 (by linarith)
    have ht' := ht
    rw [abs_div,abs_of_pos hn0] at ht'
    rw [abs_mul,abs_of_nonneg hm0,mul_div_assoc]
    have h1' : ((m:ℝ)+1)*adaptiveRadius M r.1.den≤1/(8*(r.1.den:ℝ)) := by
      simpa only [Nat.cast_succ] using h1
    exact (mul_le_mul_of_nonneg_left ht' hm0).trans (h1'.trans h2)
  · intro m hm hnr
    have hb := rational_nonresonant_mode_gap_lower r.1.den m r le_rfl hnr
    exact (by positivity : 0<1/(r.1.den:ℝ)).trans_le hb
  · intro m hm hnr
    exact adaptiveRationalWindow_relative_gap M hM r m hm hnr (y/(n:ℝ)) ht

/-- The exceptional point y=0 is null, so the actual bound holds a.e. on
the entire rescaled adaptive interval, including its endpoints. -/
theorem adaptiveRationalWindow_local_error_ae (n M : ℕ) (hn : 0<n) (hM : 0<M)
    (r : RationalCyclePoint) (C : ℝ) (hC : 0≤C)
    (hmid : ∀ z : ℝ, z≠0 → |z|/(n:ℝ)≤1/2 →
      |cosTailError n (z/(n:ℝ))-cosTailErrorProfile z|≤C/(n:ℝ)) :
    let R := (n:ℝ)*adaptiveRadius M r.1.den
    ∀ᵐ y ∂(volume.restrict (Icc (-R) R)),
      |centeredErrorPrefix n M (rationalCycleReal r+y/(n:ℝ))-
        centeredPrefixProfile M (rationalCycleReal r) y|≤
        ((2/Real.pi)*C+2)/(n:ℝ)*adaptiveLocalRealD M (rationalCycleReal r) := by
  dsimp only
  let R := (n:ℝ)*adaptiveRadius M r.1.den
  have hzero : ∀ᵐ y : ℝ ∂volume,y≠0 := by rw [ae_iff];simp
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_mono (Measure.restrict_le_self (s:=Icc (-R) R)) hzero] with y hy hy0
  exact adaptiveRationalWindow_local_error n M hn hM r y C hy0 hC (abs_le.mpr hy) hmid

#print axioms adaptiveRationalWindow_local_error
#print axioms adaptiveRationalWindow_local_error_ae
end SineSquareTail

/- SPDX-License-Identifier: MIT -/



set_option warningAsError true
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global

theorem adaptiveLocalRealD_eq_adaptiveCenterD (M : ℕ) (r : RationalCyclePoint) :
    adaptiveLocalRealD M (rationalCycleReal r)=adaptiveCenterD M r := by
  classical
  unfold adaptiveLocalRealD adaptiveCenterD
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  by_cases hr : modeResonant m (rationalCycleReal r)
  · simp [adaptiveLocalInv,hr]
  · simp [adaptiveLocalInv,hr]

/-- Fully actual local error bound on every adaptive rational window, with
the midpoint and endpoint-null-set bridge discharged. This is the precise
D/n estimate needed for the global weighted residue moments. -/
theorem adaptiveRationalWindow_actual_error_ae (n M : ℕ) (hn : 0<n) (hM : 0<M)
    (r : RationalCyclePoint) :
    let R := (n:ℝ)*adaptiveRadius M r.1.den
    ∀ᵐ y ∂(volume.restrict (Icc (-R) R)),
      |centeredErrorPrefix n M (rationalCycleReal r+y/(n:ℝ))-
        centeredPrefixProfile M (rationalCycleReal r) y|≤
        ((2/Real.pi)*(1+Real.pi^2/24)+2)/(n:ℝ)*adaptiveCenterD M r := by
  dsimp only
  rw [← adaptiveLocalRealD_eq_adaptiveCenterD]
  exact adaptiveRationalWindow_local_error_ae n M hn hM r (1+Real.pi^2/24) (by positivity)
    (fun z hz hcell => cosineTailError_uniform_midpoint n hn z hz hcell)

theorem adaptiveRationalWindow_actual_error_residue_ae (n M : ℕ) (hn : 0<n) (hM : 0<M)
    (r : RationalCyclePoint) :
    let R := (n:ℝ)*adaptiveRadius M r.1.den
    ∀ᵐ y ∂(volume.restrict (Icc (-R) R)),
      |centeredErrorPrefix n M (rationalCycleReal r+y/(n:ℝ))-
        centeredPrefixProfile M (rationalCycleReal r) y|≤
        ((2/Real.pi)*(1+Real.pi^2/24)+2)/(n:ℝ)*adaptiveD r.1.den M (adaptiveNumerator r)
          (fun m => 4/Real.pi*sineWeight (m-1)) := by
  have h := adaptiveRationalWindow_actual_error_ae n M hn hM r
  rw [adaptiveCenterD_eq_residue] at h
  exact h

#print axioms adaptiveLocalRealD_eq_adaptiveCenterD
#print axioms adaptiveRationalWindow_actual_error_ae
#print axioms adaptiveRationalWindow_actual_error_residue_ae
end SineSquareTail

/- SPDX-License-Identifier: MIT -/


set_option warningAsError true
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace SineSquareTail
open Stein61Rate

/-- Unconditional actual local normalized-test comparison on every adaptive
rational window. All scalar midpoint, nonresonance, denominator geometry,
integrability and affine rescaling hypotheses are discharged. -/
theorem adaptiveRationalWindow_actual_test_error
    (n M : ℕ) (hn : 2≤n) (hM : 0<M) (r : RationalCyclePoint)
    (p G L : ℝ) (hp : 1<p) (hp2 : p≠2) (hG : 0≤G) (hL : 0≤L)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (hb : ∀ x, |ψ x|≤G)
    (hLip : ∀ x z, |ψ x-ψ z|≤L*|x-z|) :
    let q := r.1.den
    let z := rationalCycleReal r
    let R := (n:ℝ)*adaptiveRadius M q
    let e := ((2/Real.pi)*(1+Real.pi^2/24)+2)/(n:ℝ)*adaptiveCenterD M r
    let A := ((2*Real.pi/9)/(q:ℝ)^2)*(logSinRateConst+2*p)
    let B := ((2*Real.pi/9)*(logSinRateConst+2))/(q:ℝ)^3
    let T := max 1 R
    |(n:ℝ)*(∫ x in adaptiveRationalWindow M r,ψ x*(|centeredErrorPrefix n M x|^p))-
      ψ z*(∫ y in Icc (-R) R,|centeredPrefixProfile M z y|^p)|≤
      G*(p*2^(p-1))*(e*(4*p*A^(p-1)/(p+1)+2*B^(p-1)*(T^(2-p)-1)/(2-p))+2*R*e^p)+
      (L/(n:ℝ))*(4*A^p/3+2*B^p*(T^(2-p)-1)/(2-p)) := by
  dsimp only
  let q := r.1.den
  let z := rationalCycleReal r
  let R := (n:ℝ)*adaptiveRadius M q
  let e := ((2/Real.pi)*(1+Real.pi^2/24)+2)/(n:ℝ)*adaptiveCenterD M r
  have hq : 0<q := Rat.den_pos r.1
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hδ : 0<adaptiveRadius M q := adaptiveRadius_pos hM hq
  have hR : 0≤R := by dsimp [R];positivity
  have hD : 0≤ adaptiveCenterD M r := by
    rw [← adaptiveLocalRealD_eq_adaptiveCenterD]
    exact zero_le_one.trans (adaptiveLocalRealD_ge_one M z)
  have he : 0≤e := by dsimp [e];positivity
  have hc (m : ℕ) : ((m:ℝ)+1)*z∈Set.range (Int.cast : ℤ→ℝ) ↔ q∣m+1 := by
    exact modeResonant_rat_iff m r.1
  have hlocal := adaptiveRationalWindow_actual_error_ae n M (by omega) hM r
  have h := centeredErrorPrefix_adaptive_local_test_error n M q hn hq p e G L R z hp hp2 he hG hL hR
    hc ψ hψ hb (fun x => hLip x z) hlocal
  have hscale : R/(n:ℝ)=adaptiveRadius M q := by dsimp [R];field_simp [hn0.ne']
  rw [hscale] at h
  rw [integral_Icc_eq_integral_Ioc] at h
  exact h

#print axioms adaptiveRationalWindow_actual_test_error
end SineSquareTail
