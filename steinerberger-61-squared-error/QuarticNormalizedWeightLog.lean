/- SPDX-License-Identifier: MIT -/
import QuarticProfileSharpBounds
import QuarticCanonicalPrefixTransfer
import SharpRationalPrefixIndex
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.Complex.ExponentialBounds
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology BigOperators
namespace SineResonance
open SineSquareTail Stein61 Stein61Rate Stein61Fourier

theorem log_le_half_power (x : ℝ) (hx : 0<x) :
    Real.log x≤x^(1/2:ℝ) := by
  let t := x^(1/2:ℝ)
  have ht : 0<t := Real.rpow_pos_of_pos hx _
  have hlog : Real.log x=2*Real.log t := by
    unfold t
    rw [Real.log_rpow hx]
    ring
  have hh := Real.log_le_sub_one_of_pos (show 0<t/2 by positivity)
  rw [Real.log_div ht.ne' (by norm_num)] at hh
  linarith [Real.log_two_lt_d9]

def logSqTerm (k : ℕ) : ℝ := Real.log (k:ℝ)/(k:ℝ)^2

theorem logSqTerm_nonneg (k : ℕ) : 0≤logSqTerm k := by
  by_cases hk : k=0
  · simp [logSqTerm,hk]
  · have hk1 : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
    unfold logSqTerm
    exact div_nonneg (Real.log_nonneg hk1) (sq_nonneg _)

theorem logSqTerm_le_power (k : ℕ) (hk : 0<k) :
    logSqTerm k≤(k:ℝ)^(-3/2:ℝ) := by
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk
  unfold logSqTerm
  calc
    _ ≤ (k:ℝ)^(1/2:ℝ)/(k:ℝ)^2 := div_le_div_of_nonneg_right (log_le_half_power _ hkR) (sq_nonneg _)
    _ = _ := by
      rw [←Real.rpow_natCast,←Real.rpow_sub hkR]
      norm_num

theorem logSqTerm_summable : Summable logSqTerm := by
  apply ((Real.summable_nat_rpow (p:=(-3/2:ℝ))).2 (by norm_num)).of_nonneg_of_le logSqTerm_nonneg
  intro k
  by_cases hk : k=0
  · simp [logSqTerm,hk]
  · exact logSqTerm_le_power k (Nat.pos_of_ne_zero hk)

theorem logSqTerm_tsum_le_two : (∑' k,logSqTerm k)≤2 := by
  have h0 : logSqTerm 0=0 := by simp [logSqTerm]
  have h1 : logSqTerm 1=0 := by simp [logSqTerm]
  have he : (∑' k,logSqTerm k)=∑' k : ℕ,logSqTerm (k+2) := by
    rw [←logSqTerm_summable.sum_add_tsum_nat_add 2]
    norm_num [Finset.sum_range_succ,h0,h1]
  rw [he]
  have hs : Summable (fun k : ℕ=>((k+2:ℕ):ℝ)^(-3/2:ℝ)) :=
    (summable_nat_add_iff 2).2 ((Real.summable_nat_rpow (p:=(-3/2:ℝ))).2 (by norm_num))
  have hls : Summable (fun k : ℕ=>logSqTerm (k+2)) := (summable_nat_add_iff 2).2 logSqTerm_summable
  have h := hls.tsum_le_tsum (fun k=>logSqTerm_le_power (k+2) (by omega)) hs
  refine h.trans ?_
  have ha : AntitoneOn (fun x : ℝ=>x^(-3/2:ℝ)) (Ici (1:ℝ)) :=
    (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by norm_num : (-3/2:ℝ)≤0)).mono
      (fun x hx=>(by linarith [show 1≤x from hx] : 0<x))
  have hi : IntegrableOn (fun x : ℝ=>x^(-3/2:ℝ)) (Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have hT := AntitoneOn.tsum_comp_add_le_integral (f:=fun x : ℝ=>x^(-3/2:ℝ)) 1
    (by simpa only [Nat.cast_one] using ha) (by simpa only [Nat.cast_one] using hi)
    (fun x hx=>Real.rpow_nonneg (by
      have hx' : (1:ℝ)<x := by exact_mod_cast hx
      linarith) _)
  norm_num only [Nat.cast_one] at hT
  have hI : (∫ x in Ioi (1:ℝ),x^(-3/2:ℝ))=2 := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
    norm_num
  rw [show (-(3/2):ℝ)= -3/2 by ring] at hT
  rw [hI] at hT
  simpa only [Nat.cast_ofNat,show ∀ k : ℕ,k+1+1=k+2 from fun k=>by omega] using hT

theorem logSqTerm_finset_le_two (K : Finset ℕ) : (∑ k∈K,logSqTerm k)≤2 :=
  (logSqTerm_summable.sum_le_tsum K (fun k _=>logSqTerm_nonneg k)).trans logSqTerm_tsum_le_two

theorem actual_mode_weight_formula (m : ℕ) (hm : 0 < m) :
    sharpFourierWeight m=4/(Real.pi*(4*(m:ℝ)^2-1)) := by
  unfold sharpFourierWeight sineWeight
  rw [show ((m-1:ℕ):ℝ)+1=(m:ℝ) by exact_mod_cast Nat.sub_add_cancel hm,
    mul_one_div,div_div]

theorem actual_mode_weight_ratio_le (q k : ℕ) (hq : 0<q) (hk : 0<k) :
    sharpFourierWeight (q*k)/sharpFourierWeight q≤1/(k:ℝ)^2 := by
  have hqR : (1:ℝ)≤q := by exact_mod_cast hq
  have hkR : (1:ℝ)≤k := by exact_mod_cast hk
  have hqP : 0<(q:ℝ) := by linarith
  have hkP : 0<(k:ℝ) := by linarith
  have hqD : 0<4*(q:ℝ)^2-1 := by nlinarith
  have hqk : (1:ℝ)≤(q:ℝ)*(k:ℝ) := one_le_mul_of_one_le_of_one_le hqR hkR
  have hqkD : 0<4*((q:ℝ)*(k:ℝ))^2-1 := by nlinarith
  rw [actual_mode_weight_formula q hq,actual_mode_weight_formula (q*k) (Nat.mul_pos hq hk),Nat.cast_mul]
  have h : (4/(Real.pi*(4*((q:ℝ)*(k:ℝ))^2-1)))/(4/(Real.pi*(4*(q:ℝ)^2-1))) =
      (4*(q:ℝ)^2-1)/(4*((q:ℝ)*(k:ℝ))^2-1) := by field_simp
  rw [h,div_le_div_iff₀ hqkD (by positivity)]
  nlinarith

def normalizedResWeight (q : ℕ) (K : Finset ℕ) (k : ℕ) : ℝ :=
  sharpFourierWeight (q*k)/(∑ j∈K,sharpFourierWeight (q*j))

theorem normalizedResWeight_nonneg (q : ℕ) (K : Finset ℕ) (k : ℕ) :
    0≤normalizedResWeight q K k := by
  unfold normalizedResWeight
  exact div_nonneg (sharpPrefix_weight_nonneg _) (sum_nonneg fun j _=>sharpPrefix_weight_nonneg _)

theorem normalizedResWeight_sum (q : ℕ) (K : Finset ℕ) (h1 : 1∈K) :
    (∑ k∈K,normalizedResWeight q K k)=1 := by
  unfold normalizedResWeight
  rw [←sum_div]
  have hsum : 0<∑ j∈K,sharpFourierWeight (q*j) := by
    exact (positive_sharpFourierWeight (q*1)).trans_le
      (single_le_sum (fun j _=>sharpPrefix_weight_nonneg (q*j)) h1)
  exact div_self hsum.ne'

theorem normalizedResWeight_le (q : ℕ) (K : Finset ℕ) (k : ℕ)
    (hq : 0<q) (hk : 0<k) (h1 : 1∈K) :
    normalizedResWeight q K k≤1/(k:ℝ)^2 := by
  have hsum : sharpFourierWeight q≤∑ j∈K,sharpFourierWeight (q*j) := by
    simpa only [mul_one] using
      (single_le_sum (f:=fun j=>sharpFourierWeight (q*j)) (fun j _=>sharpPrefix_weight_nonneg _) h1)
  exact (div_le_div_of_nonneg_left (sharpPrefix_weight_nonneg _) (positive_sharpFourierWeight q) hsum).trans
    (actual_mode_weight_ratio_le q k hq hk)

theorem normalizedResWeight_log_sum (q : ℕ) (K : Finset ℕ)
    (hq : 0<q) (hK : ∀k∈K,0<k) (h1 : 1∈K) :
    (∑ k∈K,normalizedResWeight q K k*Real.log k)≤2 := by
  refine (sum_le_sum (fun k hk=>?_ : ∀k∈K, normalizedResWeight q K k*Real.log k≤logSqTerm k)).trans
    (logSqTerm_finset_le_two K)
  have hkR : (1:ℝ)≤k := by exact_mod_cast hK k hk
  have h := mul_le_mul_of_nonneg_right (normalizedResWeight_le q K k hq (hK k hk) h1)
    (Real.log_nonneg hkR)
  exact h.trans_eq (by unfold logSqTerm; ring)

def normalizedResProfile (q : ℕ) (K : Finset ℕ) (y : ℝ) : ℝ :=
    ∑ k∈K,normalizedResWeight q K k*(-cosTailErrorProfile ((k:ℝ)*y))

theorem normalizedResProfile_far (q : ℕ) (K : Finset ℕ)
    (_hq : 0<q) (hK : ∀k∈K,0<k) (h1 : 1∈K) (y : ℝ) (hy : y≠0) :
    |normalizedResProfile q K y|≤1/(Real.pi*|y|) := by
  unfold normalizedResProfile
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k∈K,normalizedResWeight q K k*(1/(Real.pi*|y|)) := by
      apply sum_le_sum
      intro k hk
      have hkR : (1:ℝ)≤k := by exact_mod_cast hK k hk
      have hkP : 0<(k:ℝ) := by linarith
      rw [abs_mul,abs_of_nonneg (normalizedResWeight_nonneg q K k),abs_neg]
      apply mul_le_mul_of_nonneg_left _ (normalizedResWeight_nonneg q K k)
      refine (actual_positive_profile_abs_far _ (mul_ne_zero hkP.ne' hy)).trans ?_
      rw [abs_mul,abs_of_pos hkP]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith [mul_nonneg Real.pi_pos.le (abs_nonneg y)])
    _=_ := by rw [←sum_mul,normalizedResWeight_sum q K h1,one_mul]

theorem normalizedResProfile_log_lower (q : ℕ) (K : Finset ℕ)
    (hq : 0<q) (hK : ∀k∈K,0<k) (h1 : 1∈K) (y : ℝ) (hy : y≠0) :
    Real.log (1/|y|)-5≤normalizedResProfile q K y := by
  have hγ : Real.eulerMascheroniConstant<2/3 := Real.eulerMascheroniConstant_lt_two_thirds
  have hπ : Real.pi<4 := Real.pi_lt_four
  have hlogπ : Real.log (2*Real.pi)≤3*Real.log 2 := by
    rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,←Real.log_pow]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hlog2 := Real.log_two_lt_d9
  have hC : Real.log (2*Real.pi)+Real.eulerMascheroniConstant+2≤5 := by linarith
  unfold normalizedResProfile
  have hsum := normalizedResWeight_sum q K h1
  have hL := normalizedResWeight_log_sum q K hq hK h1
  calc
    _ ≤ Real.log (1/|y|)-Real.eulerMascheroniConstant-Real.log (2*Real.pi)-
      (∑ k∈K,normalizedResWeight q K k*Real.log k) := by linarith
    _ = ∑ k∈K,normalizedResWeight q K k*
      (Real.log (1/|y|)-Real.eulerMascheroniConstant-Real.log (2*Real.pi)-Real.log k) := by
        simp_rw [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hsum,one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro k hk
      have hkR : 0<(k:ℝ) := by exact_mod_cast hK k hk
      apply mul_le_mul_of_nonneg_left _ (normalizedResWeight_nonneg q K k)
      have h := actual_positive_profile_log_lower ((k:ℝ)*y) (mul_ne_zero hkR.ne' hy)
      rw [abs_mul,abs_of_pos hkR,show 2*Real.pi*((k:ℝ)*|y|)=(2*Real.pi)*((k:ℝ)*|y|) by ring,
        Real.log_mul (by positivity : 2*Real.pi≠0) (mul_ne_zero hkR.ne' (abs_ne_zero.mpr hy)),
        Real.log_mul hkR.ne' (abs_ne_zero.mpr hy),Real.log_div (by norm_num : (1:ℝ)≠0) (abs_ne_zero.mpr hy),
        Real.log_one] at *
      linarith

#print axioms logSqTerm_tsum_le_two
#print axioms normalizedResWeight_log_sum
#print axioms normalizedResProfile_far
#print axioms normalizedResProfile_log_lower
end SineResonance
