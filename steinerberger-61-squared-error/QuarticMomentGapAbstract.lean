/- SPDX-License-Identifier: MIT -/
import QuarticProfileSharpBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SineResonance

/-- A dyadic near-core lower bound is enough for the quartic transport gap.
In contrast to a gamma-integral calculation, this uses only one explicit
dyadic interval and a rational majorant of the far negative tail. -/
theorem quartic_moment_gap_of_log_and_far (f : ℝ→ℝ) (_hm : Measurable f)
    (hi : Integrable (fun y=>f y^4)) (hi₁ : Integrable (fun y=>|y| *f y^4))
    (hlog : ∀y≠0,Real.log (1/|y|)-5≤f y)
    (hfar : ∀y≠0,|f y|≤1/(Real.pi*|y|)) :
    1/1000 ≤ (∫ y,f y^4)/2-(∫ y,|y| *f y^4) := by
  let δ : ℝ := 1/8192
  let K : ℝ := (49/100)*(397/100)^4
  let near (y : ℝ) := (Icc (-δ) δ).indicator (fun _=>K) y
  let far (y : ℝ) := {x : ℝ|1/2< |x|}.indicator (fun x=>(1/162)*|x| ^(-2:ℝ)) y
  let w (y : ℝ) := (1/2-|y|)*f y^4
  have hδ : 0<δ := by norm_num [δ]
  have hK : 0≤K := by norm_num [K]
  have hiw : Integrable w := by
    convert (hi.const_mul (1/2:ℝ)).sub hi₁ using 1
    funext y
    unfold w
    change (1/2-|y|)*f y^4=1/2*f y^4-|y| *f y^4
    ring
  have hin : Integrable near := (integrable_indicator_iff measurableSet_Icc).2
    (integrableOn_const (by simp [δ]))
  have hfarint : Integrable (fun y : ℝ=>Ioi (1/2:ℝ) |>.indicator (fun y=>y^(-2:ℝ)) y) :=
    (integrable_indicator_iff measurableSet_Ioi).2 (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num))
  have hfarref : Integrable (fun y : ℝ=>Iio (-(1/2):ℝ) |>.indicator (fun y=>(-y)^(-2:ℝ)) y) := by
    have h := hfarint.comp_neg
    convert h using 1
    funext y
    by_cases hy : y< -(1/2:ℝ)
    · simp only [indicator_of_mem (show y∈Iio (-(1/2):ℝ) from hy)]
      rw [indicator_of_mem (show -y∈Ioi (1/2:ℝ) from by change 1/2 < -y; linarith)]
    · rw [indicator_of_notMem (show y∉Iio (-(1/2):ℝ) from hy),
        indicator_of_notMem (show -y∉Ioi (1/2:ℝ) from fun h=>hy (by linarith [show 1/2 < -y from h]))]
  have hefar : far = fun y=>(1/162:ℝ)*((Ioi (1/2:ℝ)).indicator (fun y=>y^(-2:ℝ)) y+
    (Iio (-(1/2):ℝ)).indicator (fun y=>(-y)^(-2:ℝ)) y) := by
    funext y
    unfold far
    by_cases hy : 0≤y
    · rw [indicator_of_notMem (show y∉Iio (-(1/2):ℝ) from by
        intro h; linarith [show y< -(1/2:ℝ) from h]),add_zero]
      by_cases ht : 1/2<y
      · rw [indicator_of_mem (show y∈{x : ℝ|1/2< |x|} from by simpa [abs_of_nonneg hy] using ht),indicator_of_mem (show y∈Ioi (1/2:ℝ) from ht),abs_of_nonneg hy]
      · rw [indicator_of_notMem (show y∉{x : ℝ|1/2< |x|} from by simpa [abs_of_nonneg hy] using ht),indicator_of_notMem (show y∉Ioi (1/2:ℝ) from ht),mul_zero]
    · rw [indicator_of_notMem (show y∉Ioi (1/2:ℝ) from by
        intro h; exact hy (by linarith [show 1/2<y from h])),zero_add]
      by_cases ht : y< -(1/2:ℝ)
      · rw [indicator_of_mem (show y∈{x : ℝ|1/2< |x|} from by change 1/2< |y|; rw [abs_of_neg (lt_of_not_ge hy)]; linarith),indicator_of_mem (show y∈Iio (-(1/2):ℝ) from ht),abs_of_neg (lt_of_not_ge hy)]
      · rw [indicator_of_notMem (show y∉{x : ℝ|1/2< |x|} from fun h=>ht (by have hh : 1/2< |y| := h; rw [abs_of_neg (lt_of_not_ge hy)] at hh; linarith)),
        indicator_of_notMem (show y∉Iio (-(1/2):ℝ) from ht),mul_zero]
  have hif : Integrable far := by
    rw [hefar]
    exact (hfarint.add hfarref).const_mul _
  have hnint : (∫ y,near y)=2*δ*K := by
    unfold near
    rw [integral_indicator measurableSet_Icc,integral_const,measureReal_restrict_apply MeasurableSet.univ]
    simp
    left
    rw [max_eq_left (by linarith : 0≤δ+δ)]; ring
  have hfint : (∫ y,far y)=2/81 := by
    rw [hefar,integral_const_mul,integral_add hfarint hfarref,integral_indicator measurableSet_Ioi,integral_indicator measurableSet_Iio]
    rw [←integral_Iic_eq_integral_Iio]
    have he := integral_comp_neg_Iic (-(1/2):ℝ) (fun x : ℝ=>x^(-2:ℝ))
    rw [neg_neg] at he
    rw [he]
    rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
    norm_num
  have hpoint : ∀ᵐ y : ℝ ∂volume, near y-far y≤w y := by
    filter_upwards [volume.ae_ne (0:ℝ)] with y hy
    by_cases hyN : |y|≤δ
    · have hyn : y∈Icc (-δ) δ := abs_le.mp hyN
      have hyfar : y∉{x : ℝ|1/2< |x|} := by intro hh; dsimp [δ] at hyN; linarith [show 1/2< |y| from hh]
      unfold near far w
      rw [indicator_of_mem hyn,indicator_of_notMem hyfar,sub_zero]
      have hlog' : 13*Real.log 2≤Real.log (1/|y|) := by
        rw [show 13*Real.log 2=Real.log ((2:ℝ)^13) by rw [Real.log_pow]; norm_num]
        apply Real.log_le_log (by positivity : 0<(2:ℝ)^13)
        rw [le_div_iff₀ (abs_pos.mpr hy)]
        norm_num [δ] at hyN ⊢
        linarith
      have hfy : (397/100:ℝ)≤f y := by
        linarith [hlog y hy,hlog',Real.log_two_gt_d9]
      have hpow : (397/100:ℝ)^4≤f y^4 :=
        pow_le_pow_left₀ (by norm_num) hfy 4
      unfold K
      exact mul_le_mul (by dsimp [δ] at hyN; linarith) hpow (by positivity) (by dsimp [δ] at hyN; linarith)
    · have hn : y∉Icc (-δ) δ := fun h=>hyN (abs_le.mpr h)
      unfold near far w
      rw [indicator_of_notMem hn,zero_sub]
      by_cases hyF : 1/2< |y|
      · rw [indicator_of_mem (show y∈{x : ℝ|1/2< |x|} from hyF)]
        have hpow := pow_le_pow_left₀ (abs_nonneg _) (hfar y hy) 4
        have hp : (3:ℝ)<Real.pi := Real.pi_gt_three
        have hbound : f y^4 ≤ 1/(81*|y| ^4) := by
          rw [←abs_pow,abs_of_nonneg (by positivity)] at hpow
          refine hpow.trans ?_
          rw [div_pow,one_pow,mul_pow]
          apply one_div_le_one_div_of_le (by positivity)
          gcongr
          have hh := pow_le_pow_left₀ (by norm_num : 0≤(3:ℝ)) hp.le 4
          norm_num at hh ⊢
          exact hh
        have ht : |y|-1/2≤ |y| ^2/2 := by nlinarith [sq_nonneg (|y|-1)]
        have hxy := mul_le_mul ht hbound (by positivity) (by positivity)
        rw [Real.rpow_neg (abs_nonneg _),show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast]
        have he : (|y| ^2/2)*(1/(81*|y| ^4))=(1/162:ℝ)*(|y| ^2)⁻¹ := by
          field_simp [abs_ne_zero.mpr hy]
          norm_num
        rw [he] at hxy
        linarith
      · rw [indicator_of_notMem (show y∉{x : ℝ|1/2< |x|} from hyF),neg_zero]
        exact mul_nonneg (by linarith) (by positivity)
  have h := integral_mono_ae (hin.sub hif) hiw hpoint
  change (∫ y,near y-far y)≤_ at h
  rw [MeasureTheory.integral_sub hin hif,hnint,hfint] at h
  have hw : (∫ y,w y)=(∫ y,f y^4)/2-(∫ y,|y| *f y^4) := by
    unfold w
    simp_rw [sub_mul]
    rw [MeasureTheory.integral_sub (hi.const_mul _) hi₁,MeasureTheory.integral_const_mul]
    ring
  rw [hw] at h
  have hh : (1/1000:ℝ)<2*δ*K-2/81 := by norm_num [δ,K]
  linarith

#print axioms quartic_moment_gap_of_log_and_far
end SineResonance
