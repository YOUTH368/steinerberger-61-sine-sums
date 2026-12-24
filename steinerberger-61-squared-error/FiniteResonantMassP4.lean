/- SPDX-License-Identifier: MIT -/
import SingleModeActualProfileDerivative
import GeneralLpEnvelope
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter Finset
open scoped Topology
namespace SineResonance
open SineSquareTail Stein61Rate

/-- Actual positive-tail resonant profile, a finite weighted sum of the
public negative-sign scalar profiles. Frequencies are positive integers. -/
def finiteResProfile (S : Finset ℕ) (b : ℕ→ℝ) (y : ℝ) : ℝ :=
  ∑ m∈S, -b m*cosTailErrorProfile ((m:ℝ)*y)

def finiteResCos (S : Finset ℕ) (b : ℕ→ℝ) (y : ℝ) : ℝ :=
  ∑ m∈S,b m*Real.cos (2*Real.pi*(m:ℝ)*y)

theorem finiteResProfile_hasDerivAt (S : Finset ℕ) (b : ℕ→ℝ)
    (hS : ∀ m∈S,0<m) (y : ℝ) (hy : y≠0) :
    HasDerivAt (finiteResProfile S b) (-finiteResCos S b y/y) y := by
  have hterm (m : ℕ) (hm : m∈S) :
      HasDerivAt (fun x=>-b m*cosTailErrorProfile ((m:ℝ)*x))
        ((-b m*Real.cos (2*Real.pi*(m:ℝ)*y))/y) y := by
    have hmR : (m:ℝ)≠0 := by exact_mod_cast (hS m hm).ne'
    have h := ((actualProfile_hasDerivAt ((m:ℝ)*y) (mul_ne_zero hmR hy)).comp y
      ((hasDerivAt_id y).const_mul (m:ℝ))).const_mul (-b m)
    have he : (-b m*Real.cos (2*Real.pi*(m:ℝ)*y))/y = -b m*(Real.cos (2*Real.pi*((m:ℝ)*y))/((m:ℝ)*y)*((m:ℝ)*1)) := by
      rw [show 2*Real.pi*(m:ℝ)*y=2*Real.pi*((m:ℝ)*y) by ring]
      field_simp [hmR,hy]
    rw [he]
    exact h
  have hs := HasDerivAt.fun_sum (u:=S) hterm
  unfold finiteResProfile finiteResCos
  have he : -(∑ m∈S,b m*Real.cos (2*Real.pi*(m:ℝ)*y))/y=
      ∑ m∈S,(-b m*Real.cos (2*Real.pi*(m:ℝ)*y))/y := by
    rw [←Finset.sum_div,←Finset.sum_neg_distrib]
    apply congrArg (fun z : ℝ=>z/y)
    apply Finset.sum_congr rfl
    intro m hm
    ring
  rw [he]
  exact hs

/-- The existing profile envelope is monotone under positive integer dilation.
This removes all frequency dependence from the finite-profile estimates. -/
theorem profile_power_bound_dilated (p y : ℝ) (hp : 1<p) (hy : y≠0)
    (m : ℕ) (hm : 0<m) :
    |cosTailErrorProfile ((m:ℝ)*y)|^p≤localLpEnvelope p y := by
  have hmR : 1≤(m:ℝ) := by exact_mod_cast hm
  have hm0 : 0<(m:ℝ) := by positivity
  have hmy := mul_ne_zero hm0.ne' hy
  apply (cosTailErrorProfile_power_bound p (by linarith) _ hmy).trans
  have hAbs : |y|≤|(m:ℝ)*y| := by
    rw [abs_mul,abs_of_pos hm0]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hmR (abs_nonneg y)
  have hpos : 0 < |y| := abs_pos.mpr hy
  unfold localLpEnvelope
  by_cases hsmall : |y|≤1
  · rw [if_pos hsmall]
    by_cases hsmall' : |(m:ℝ)*y|≤1
    · rw [if_pos hsmall']
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hpos hAbs (by norm_num)) (Real.rpow_nonneg (by linarith [logSinRateConst_nonneg]) _)
    · rw [if_neg hsmall']
      have h1 : |(m:ℝ)*y|^(-p)≤1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
      have hC : 1≤(logSinRateConst+2*p)^p :=
        Real.one_le_rpow (by linarith [logSinRateConst_nonneg]) (by linarith)
      have hY : 1≤|y|^(-(1/2):ℝ) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpos hsmall (by norm_num)
      exact h1.trans (by simpa only [one_mul] using mul_le_mul hC hY zero_le_one (by positivity))
  · rw [if_neg hsmall,if_neg (fun hh=>hsmall (hAbs.trans hh))]
    exact Real.rpow_le_rpow_of_nonpos hpos hAbs (by linarith)

def finiteProfileBound (S : Finset ℕ) (b : ℕ→ℝ) (p : ℝ) : ℝ :=
  (S.card:ℝ)^(p-1)*∑ m∈S,|b m|^p

theorem finiteProfileBound_nonneg (S : Finset ℕ) (b : ℕ→ℝ) (p : ℝ) :
    0≤finiteProfileBound S b p := by
  unfold finiteProfileBound
  positivity

theorem finiteResProfile_envelope (S : Finset ℕ) (b : ℕ→ℝ)
    (hS : ∀ m∈S,0<m) (p y : ℝ) (hp : 1<p) (hy : y≠0) :
    |finiteResProfile S b y|^p≤finiteProfileBound S b p*localLpEnvelope p y := by
  let f (m : ℕ) := -b m*cosTailErrorProfile ((m:ℝ)*y)
  have hsum : |finiteResProfile S b y|≤∑ m∈S,|f m| := Finset.abs_sum_le_sum_abs _ _
  have hpow := Real.rpow_le_rpow (abs_nonneg _) hsum (by linarith : 0≤p)
  refine hpow.trans ((Real.rpow_sum_le_const_mul_sum_rpow S f hp.le).trans ?_)
  have hb (m : ℕ) (hm : m∈S) : |f m|^p≤|b m|^p*localLpEnvelope p y := by
    unfold f
    rw [abs_mul,abs_neg,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_left (profile_power_bound_dilated p y hp hy m (hS m hm)) (by positivity)
  calc
    _≤(S.card:ℝ)^(p-1)*∑ m∈S,|b m|^p*localLpEnvelope p y :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hb) (by positivity)
    _=finiteProfileBound S b p*localLpEnvelope p y := by
      unfold finiteProfileBound
      rw [←Finset.sum_mul]
      ring

theorem finiteResProfile_power_integrable (S : Finset ℕ) (b : ℕ→ℝ)
    (hS : ∀ m∈S,0<m) (p : ℝ) (hp : 1<p) :
    Integrable (fun y=>|finiteResProfile S b y|^p) := by
  apply ((localLpEnvelope_integrable p hp).const_mul (finiteProfileBound S b p)).mono'
  · have hmeas : Measurable (finiteResProfile S b) := by
      unfold finiteResProfile
      have h := cosTailErrorProfile_measurable
      fun_prop
    exact (show Measurable (fun y=>|finiteResProfile S b y|^p) by fun_prop).aestronglyMeasurable
  · filter_upwards [volume.ae_ne (0:ℝ)] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact finiteResProfile_envelope S b hS p y hp hy

theorem finiteResCos_abs_bound (S : Finset ℕ) (b : ℕ→ℝ) (y : ℝ) :
    |finiteResCos S b y|≤∑ m∈S,|b m| := by
  unfold finiteResCos
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm=>?_ )
  rw [abs_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)

theorem finiteResP4_mixed_integrable (S : Finset ℕ) (b : ℕ→ℝ)
    (hS : ∀ m∈S,0<m) :
    Integrable (fun y=>finiteResProfile S b y^3*finiteResCos S b y) := by
  let A := ∑ m∈S,|b m|
  apply ((finiteResProfile_power_integrable S b hS 3 (by norm_num)).const_mul A).mono'
  · have hmeas : Measurable (finiteResProfile S b) := by
      unfold finiteResProfile
      have h := cosTailErrorProfile_measurable
      fun_prop
    unfold finiteResCos
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  · apply Eventually.of_forall
    intro y
    rw [Real.norm_eq_abs,abs_mul,abs_pow]
    exact (mul_le_mul_of_nonneg_left (finiteResCos_abs_bound S b y) (by positivity)).trans_eq (by unfold A; rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]; exact mul_comm (|finiteResProfile S b y|^3) (∑ m∈S,|b m|))

def finiteResP4Primitive (S : Finset ℕ) (b : ℕ→ℝ) (y : ℝ) : ℝ :=
  y*finiteResProfile S b y^4

def finiteResP4Derivative (S : Finset ℕ) (b : ℕ→ℝ) (y : ℝ) : ℝ :=
  finiteResProfile S b y^4-4*finiteResProfile S b y^3*finiteResCos S b y

theorem finiteResP4Primitive_hasDerivAt (S : Finset ℕ) (b : ℕ→ℝ)
    (hS : ∀ m∈S,0<m) (y : ℝ) (hy : y≠0) :
    HasDerivAt (finiteResP4Primitive S b) (finiteResP4Derivative S b y) y := by
  have h := (hasDerivAt_id y).mul ((finiteResProfile_hasDerivAt S b hS y hy).pow 4)
  unfold finiteResP4Primitive finiteResP4Derivative
  have he : finiteResProfile S b y^4-4*finiteResProfile S b y^3*finiteResCos S b y =
      1*finiteResProfile S b y^4+y*((4:ℝ)*finiteResProfile S b y^3*(-finiteResCos S b y/y)) := by
    field_simp [hy]
    ring
  rw [he]
  exact h

theorem finiteResP4Derivative_integrable (S : Finset ℕ) (b : ℕ→ℝ)
    (hS : ∀ m∈S,0<m) : Integrable (finiteResP4Derivative S b) := by
  have hP := finiteResProfile_power_integrable S b hS 4 (by norm_num)
  have hQ := finiteResP4_mixed_integrable S b hS
  have hP' : Integrable (fun y=>finiteResProfile S b y^4) := by
    convert hP using 1
    funext y
    rw [show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast]
    exact (Even.pow_abs (by decide : Even 4) _).symm
  convert hP'.sub (hQ.const_mul 4) using 1
  funext y
  unfold finiteResP4Derivative
  change finiteResProfile S b y^4-4*finiteResProfile S b y^3*finiteResCos S b y =
    finiteResProfile S b y^4-4*(finiteResProfile S b y^3*finiteResCos S b y)
  ring

theorem finiteResP4Primitive_near_bound (S : Finset ℕ) (b : ℕ→ℝ) (hS : ∀ m∈S,0<m)
    (y : ℝ) (hy : |y|≤1) :
    ‖finiteResP4Primitive S b y‖≤
      (finiteProfileBound S b 4*(logSinRateConst+8)^4)* |y|^((1/2):ℝ) := by
  by_cases h0 : y=0
  · subst y
    simp [finiteResP4Primitive]
  · have h := finiteResProfile_envelope S b hS 4 y (by norm_num) h0
    unfold localLpEnvelope at h
    rw [if_pos hy] at h
    rw [show 2*(4:ℝ)=8 by norm_num] at h
    have he (x : ℝ) : x^(4:ℝ)=x^4 := Real.rpow_natCast x 4
    rw [he,he] at h
    unfold finiteResP4Primitive
    rw [Real.norm_eq_abs,abs_mul,abs_pow]
    calc
      _≤|y| *(finiteProfileBound S b 4*((logSinRateConst+8)^4* |y|^(-(1/2):ℝ))) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _=_ := by
        rw [show |y|^((1/2):ℝ)=|y| * |y|^(-(1/2):ℝ) by
          nth_rw 2 [←Real.rpow_one |y|]
          rw [←Real.rpow_add (abs_pos.mpr h0)]
          congr 1
          norm_num]
        ring

theorem finiteResP4Primitive_far_bound (S : Finset ℕ) (b : ℕ→ℝ) (hS : ∀ m∈S,0<m)
    (y : ℝ) (hy : 1 < |y|) :
    ‖finiteResP4Primitive S b y‖≤finiteProfileBound S b 4* |y|^(-(3:ℝ)) := by
  have h0 : y≠0 := by intro h; norm_num [h] at hy
  have h := finiteResProfile_envelope S b hS 4 y (by norm_num) h0
  unfold localLpEnvelope at h
  rw [if_neg (not_le_of_gt hy)] at h
  have he (x : ℝ) : x^(4:ℝ)=x^4 := Real.rpow_natCast x 4
  rw [he] at h
  unfold finiteResP4Primitive
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  calc
    _≤|y| *(finiteProfileBound S b 4* |y|^(-(4:ℝ))) :=
      mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _=_ := by
      have he : |y| * |y|^(-(4:ℝ))=|y|^(-(3:ℝ)) := by
        nth_rw 1 [←Real.rpow_one |y|]
        rw [←Real.rpow_add (abs_pos.mpr h0)]
        congr 1
        norm_num
      rw [←he]
      ring

theorem finiteResP4Primitive_continuousAt_zero (S : Finset ℕ) (b : ℕ→ℝ)
    (hS : ∀ m∈S,0<m) : ContinuousAt (finiteResP4Primitive S b) 0 := by
  unfold ContinuousAt
  have hz : finiteResP4Primitive S b 0=0 := by simp [finiteResP4Primitive]
  rw [hz,tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _))
  · filter_upwards [(continuous_abs.continuousAt (x:=(0:ℝ))).tendsto.eventually
      (Iio_mem_nhds (show |(0:ℝ)|<1 by norm_num))] with y hy
    exact finiteResP4Primitive_near_bound S b hS y hy.le
  · have hA : Tendsto (fun y : ℝ=>|y|) (𝓝 0) (𝓝 0) := by simpa using (continuous_abs.continuousAt (x:=(0:ℝ))).tendsto
    have h := (Real.continuousAt_rpow_const 0 (1/2) (Or.inr (by norm_num))).tendsto.comp hA
    simp only [Real.zero_rpow (by norm_num : (1/2:ℝ)≠0)] at h
    simpa using h.const_mul (finiteProfileBound S b 4*(logSinRateConst+8)^4)

theorem finiteResP4Primitive_tendsto_top (S : Finset ℕ) (b : ℕ→ℝ)
    (hS : ∀ m∈S,0<m) : Tendsto (finiteResP4Primitive S b) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : Tendsto (fun y : ℝ=>|y|) atTop atTop := by
    apply tendsto_id.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
    simp [abs_of_nonneg hy]
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _))
  · filter_upwards [h.eventually (eventually_gt_atTop (1:ℝ))] with y hy
    exact finiteResP4Primitive_far_bound S b hS y hy
  · simpa using ((tendsto_rpow_neg_atTop (show 0<(3:ℝ) by norm_num)).comp h).const_mul (finiteProfileBound S b 4)

theorem finiteResP4Primitive_tendsto_bot (S : Finset ℕ) (b : ℕ→ℝ)
    (hS : ∀ m∈S,0<m) : Tendsto (finiteResP4Primitive S b) atBot (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : Tendsto (fun y : ℝ=>|y|) atBot atTop := by
    apply tendsto_neg_atBot_atTop.congr'
    filter_upwards [eventually_le_atBot (0:ℝ)] with y hy
    simp [abs_of_nonpos hy]
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _))
  · filter_upwards [h.eventually (eventually_gt_atTop (1:ℝ))] with y hy
    exact finiteResP4Primitive_far_bound S b hS y hy
  · simpa using ((tendsto_rpow_neg_atTop (show 0<(3:ℝ) by norm_num)).comp h).const_mul (finiteProfileBound S b 4)

/-- Exact resonant mass correction identity p=4 for every finite set of
positive frequencies and arbitrary real coefficients. This is the actual
scalar-profile integration-by-parts equality A_r=M_r/2. -/
theorem finiteResP4_mass_correction (S : Finset ℕ) (b : ℕ→ℝ)
    (hS : ∀ m∈S,0<m) :
    (∫ y,finiteResProfile S b y^3*finiteResCos S b y)=
      (∫ y,finiteResProfile S b y^4)/4 := by
  have hi := finiteResP4Derivative_integrable S b hS
  have hc := finiteResP4Primitive_continuousAt_zero S b hS
  have htop := integral_Ioi_of_hasDerivAt_of_tendsto hc.continuousWithinAt
    (fun x hx=>finiteResP4Primitive_hasDerivAt S b hS x (ne_of_gt hx)) hi.integrableOn
    (finiteResP4Primitive_tendsto_top S b hS)
  have hbot := integral_Iic_of_hasDerivAt_of_tendsto hc.continuousWithinAt
    (fun x hx=>finiteResP4Primitive_hasDerivAt S b hS x (ne_of_lt hx)) hi.integrableOn
    (finiteResP4Primitive_tendsto_bot S b hS)
  have hz : finiteResP4Primitive S b 0=0 := by simp [finiteResP4Primitive]
  rw [hz,sub_zero] at htop hbot
  have hA := integral_add_compl (μ:=volume) (s:=Iic (0:ℝ)) measurableSet_Iic hi
  rw [compl_Iic,hbot,htop,add_zero] at hA
  have hPi : Integrable (fun y=>finiteResProfile S b y^4) := by
    have h := finiteResProfile_power_integrable S b hS 4 (by norm_num)
    convert h using 1
    funext y
    rw [show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast]
    exact (Even.pow_abs (by decide : Even 4) _).symm
  unfold finiteResP4Derivative at hA
  rw [show (fun y=>finiteResProfile S b y^4-4*finiteResProfile S b y^3*finiteResCos S b y)=
      (fun y=>finiteResProfile S b y^4-4*(finiteResProfile S b y^3*finiteResCos S b y)) by funext y; ring,
    integral_sub hPi ((finiteResP4_mixed_integrable S b hS).const_mul 4),integral_const_mul] at hA
  linarith

#print axioms finiteResProfile_hasDerivAt
#print axioms finiteResProfile_envelope
#print axioms finiteResP4_mass_correction
end SineResonance
