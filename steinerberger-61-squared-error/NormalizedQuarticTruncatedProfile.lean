/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticFullScalarGap
import NormalizedQuarticFullPhase
import QuarticCanonicalGridMomentGap
import ActualQuarticNormalizedFiniteSymmetry
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace NormalizedQuarticGap
open SineResonance SineSquareTail Stein61Rate SingleModeSuperquadratic NormalizedQuarticBox

def truncatedResProfile (M q : ℕ) (y : ℝ) : ℝ :=
  finiteResProfile ((sharpPositivePrefix (M/q)).image (fun k=>q*k)) sharpFourierWeight y

def truncatedCubicCoefficient (M q m : ℕ) : ℝ :=
  ∫ y,truncatedResProfile M q y^3*Real.cos (2*Real.pi*(m:ℝ)*y)

def truncatedM (M q : ℕ) : ℝ := ∫ y,truncatedResProfile M q y^4

def truncatedBTerm (M q k : ℕ) : ℝ :=
  if q∣k+1 then 0 else qWeight 1 k*truncatedCubicCoefficient M q (k+1)

def truncatedB (M q : ℕ) : ℝ := 2*∑ k∈range M,truncatedBTerm M q k

def truncatedD2 (M q a : ℕ) : ℝ :=
  2*∑ k∈range M,truncatedBTerm M q k*phaseFive (((k+1)*a:ℕ)*Real.pi/(q:ℝ))

theorem prefixModes_eq_sharpPositivePrefix (N : ℕ) : prefixModes N=sharpPositivePrefix N := by
  ext k
  rw [prefixModes_mem,sharpPositivePrefix_mem]

theorem actual_weight_eq_mass_mul (q k : ℕ) (hq:0<q) (hk:0<k) :
    sharpFourierWeight (q*k)=qWeightMass q*fullResWeight q k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [fullResWeight_succ,←qWeight_eq_actual q j hq]
  field_simp [(qWeightMass_pos q hq).ne']

theorem truncatedResProfile_eq_scaled (M q : ℕ) (hq:0<q) (y : ℝ) :
    truncatedResProfile M q y=qWeightMass q*
      finiteResProfile (prefixModes (M/q)) (fullResWeight q) ((q:ℝ)*y) := by
  unfold truncatedResProfile
  rw [finiteResProfile_eq_positive_sum,finiteResProfile_eq_positive_sum,prefixModes_eq_sharpPositivePrefix,
    Finset.sum_image (fun a _ b _ h=>Nat.eq_of_mul_eq_mul_left hq h),Finset.mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk0 := (sharpPositivePrefix_mem (M/q) k).1 hk |>.1
  rw [actual_weight_eq_mass_mul q k hq hk0]
  unfold positiveProfile
  rw [Nat.cast_mul,show (q:ℝ)*(k:ℝ)*y=(k:ℝ)*((q:ℝ)*y) by ring]
  ring

theorem truncatedResProfile_grid_eq (M Q h : ℕ) (hQ:0<Q) (y : ℝ) :
    truncatedResProfile M (gridReducedDenom Q h) y =
      finiteResProfile (resonantModes (sharpPositivePrefix M) Q h) sharpFourierWeight y := by
  unfold truncatedResProfile
  rw [prefix_resonant_image M Q h hQ]

theorem truncatedCubicCoefficient_eq_scaled (M q m : ℕ) (hq:0<q) :
    truncatedCubicCoefficient M q m=(qWeightMass q)^3/(q:ℝ)*
      (∫ t,finiteResProfile (prefixModes (M/q)) (fullResWeight q) t^3*
        Real.cos (2*Real.pi*((m:ℝ)/(q:ℝ))*t)) := by
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  let f (t : ℝ) := finiteResProfile (prefixModes (M/q)) (fullResWeight q) t^3*
    Real.cos (2*Real.pi*((m:ℝ)/(q:ℝ))*t)
  have he : (fun y=>truncatedResProfile M q y^3*Real.cos (2*Real.pi*(m:ℝ)*y)) =
      (fun y=>(qWeightMass q)^3*f ((q:ℝ)*y)) := by
    funext y
    rw [truncatedResProfile_eq_scaled M q hq,mul_pow]
    unfold f
    rw [show 2*Real.pi*((m:ℝ)/(q:ℝ))*((q:ℝ)*y)=2*Real.pi*(m:ℝ)*y by field_simp]
    ring
  unfold truncatedCubicCoefficient
  rw [he,integral_const_mul,Measure.integral_comp_mul_left f]
  simp only [abs_of_pos (inv_pos.mpr hqR),smul_eq_mul,div_eq_mul_inv]
  unfold f
  ring

theorem truncatedM_grid_eq (M Q : ℕ) (hQ:0<Q) (r:ℝ) :
    truncatedM M (gridReducedDenom Q (gridRootIndex Q r))=
      gridAtomMass (sharpPositivePrefix M) sharpFourierWeight Q 4 r := by
  unfold truncatedM
  simp_rw [truncatedResProfile_grid_eq M Q _ hQ]
  rw [gridAtomMass_eq_resonantMass]
  rfl

theorem truncatedResProfile_zero (M q : ℕ) (h: M<q) (y:ℝ) :
    truncatedResProfile M q y=0 := by
  unfold truncatedResProfile finiteResProfile
  rw [Nat.div_eq_of_lt h]
  have hz : sharpPositivePrefix 0=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.2
    intro k hk
    have hh := (sharpPositivePrefix_mem 0 k).1 hk
    omega
  simp [hz]

theorem truncatedM_zero (M q : ℕ) (h:M<q) : truncatedM M q=0 := by
  unfold truncatedM
  simp_rw [truncatedResProfile_zero M q h,zero_pow (by decide : (4:ℕ)≠0),integral_zero]

theorem truncatedCubicCoefficient_zero (M q m : ℕ) (h:M<q) :
    truncatedCubicCoefficient M q m=0 := by
  unfold truncatedCubicCoefficient
  simp_rw [truncatedResProfile_zero M q h,zero_pow (by decide : (3:ℕ)≠0),zero_mul,integral_zero]

theorem truncatedB_zero (M q : ℕ) (h:M<q) : truncatedB M q=0 := by
  unfold truncatedB truncatedBTerm
  simp_rw [truncatedCubicCoefficient_zero M q _ h,mul_zero,ite_self,Finset.sum_const_zero,mul_zero]

theorem truncatedD2_zero (M q a : ℕ) (h:M<q) : truncatedD2 M q a=0 := by
  unfold truncatedD2 truncatedBTerm
  simp_rw [truncatedCubicCoefficient_zero M q _ h,mul_zero,ite_self,zero_mul,Finset.sum_const_zero,mul_zero]

theorem truncatedB_one (M:ℕ) : truncatedB M 1=0 := by
  unfold truncatedB truncatedBTerm
  simp

theorem truncatedD2_one (M a:ℕ) : truncatedD2 M 1 a=0 := by
  unfold truncatedD2 truncatedBTerm
  simp

#print axioms truncatedResProfile_eq_scaled
#print axioms truncatedCubicCoefficient_eq_scaled
#print axioms truncatedM_grid_eq
end NormalizedQuarticGap
