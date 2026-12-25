/- SPDX-License-Identifier: MIT -/
import LargePowerGenericCosineCore
set_option warningAsError true
set_option maxHeartbeats 300000
noncomputable section
open Filter Set Finset MeasureTheory
open scoped BigOperators
namespace SineLargePower
open NormalizedQuarticGap

theorem genPowerCosine_mid_lower (H:ℝ→ℝ) (q n:ℕ) (hF:Integrable (genPowerCosine H q n)) (a:ℝ)
    (ha:3≤a) (hEnv:∀ y:ℝ,y≠0→|H y|≤max (-Real.log |y|-2) 1) :
    -(a-2)^n ≤ ∫ y in Icc (Real.exp (-a)) (1:ℝ),genPowerCosine H q n y := by
  have hcut : Real.exp (-a)≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have hI : IntegrableOn (fun _ : ℝ=> -(a-2)^n) (Icc (Real.exp (-a)) (1:ℝ)) :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have h := setIntegral_mono_on hI hF.integrableOn measurableSet_Icc (fun y hy=>by
    have hy0 : 0<y := (Real.exp_pos _).trans_le hy.1
    have hlog := Real.log_le_log (Real.exp_pos (-a)) hy.1
    rw [Real.log_exp] at hlog
    have hH := hEnv y hy0.ne'
    rw [abs_of_pos hy0] at hH
    have hH' : |H y|≤a-2 := hH.trans (max_le (by linarith) (by linarith))
    have habs : |genPowerCosine H q n y|≤(a-2)^n := by
      unfold genPowerCosine
      rw [abs_mul,abs_pow]
      exact (mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) (Real.abs_cos_le_one _)).trans
        (pow_le_pow_left₀ (abs_nonneg _) hH' _)
    exact (neg_le_neg habs).trans (neg_abs_le _))
  rw [setIntegral_const,smul_eq_mul] at h
  have hV : volume.real (Icc (Real.exp (-a)) (1:ℝ))=1-Real.exp (-a) := by
    rw [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hcut)]
  rw [hV] at h
  have hp : 0≤(a-2)^n := pow_nonneg (by linarith) _
  have hV' : 0≤Real.exp (-a) := (Real.exp_pos _).le
  exact (by nlinarith only [mul_nonneg hp hV'] : -(a-2)^n≤(1-Real.exp (-a))*(-(a-2)^n)).trans h

theorem genPowerCosine_far_lower (H:ℝ→ℝ) (q n:ℕ) (hn:1<n)
    (hF:Integrable (genPowerCosine H q n)) (hFar:∀ y:ℝ,y≠0→|H y|≤1/|y|) :
    -(1/((n:ℝ)-1))≤∫ y in Ioi (1:ℝ),genPowerCosine H q n y := by
  have h := setIntegral_mono_on ((reciprocal_power_integrable_Ioi_one n hn).neg)
    hF.integrableOn measurableSet_Ioi (fun y hy=>by
      have hy0 : 0<y := by have := mem_Ioi.mp hy; linarith
      have hH := hFar y hy0.ne'
      rw [abs_of_pos hy0] at hH
      have hAbs : |genPowerCosine H q n y|≤(1/y)^n := by
        unfold genPowerCosine
        rw [abs_mul,abs_pow]
        exact (mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) (Real.abs_cos_le_one _)).trans
          (pow_le_pow_left₀ (abs_nonneg _) hH n)
      exact (neg_le_neg hAbs).trans (neg_abs_le _))
  change (∫ y in Ioi (1:ℝ),-(1/y)^n) ≤ ∫ y in Ioi (1:ℝ),genPowerCosine H q n y at h
  rwa [integral_neg,reciprocal_power_integral_Ioi_one n hn] at h

/-- Exact analytic signed cosine estimate. The input logarithmic lower
profile will be the actual q-mixture lower at a=7/2 or a=25/8. -/
theorem genPowerCosine_lower (H:ℝ→ℝ) (q n:ℕ) (hq:2≤q) (hn:1<n) (a:ℝ)
    (hI:Integrable (genPowerCosine H q n)) (he:∀ y,H (-y)=H y)
    (ha:3≤a) (hcut:Real.exp (-a)≤1/6)
    (hlower:∀ y:ℝ,y≠0→ -Real.log |y|-a≤H y)
    (hEnv:∀ y:ℝ,y≠0→|H y|≤max (-Real.log |y|-2) 1)
    (hFarEnv:∀ y:ℝ,y≠0→|H y|≤1/|y|) :
    Real.exp (-a)*(n.factorial:ℝ)-2*(a-2)^n-2/((n:ℝ)-1)≤
      ∫ y,genPowerCosine H q n y := by
  let A:=Ioo (0:ℝ) (Real.exp (-a))
  let B:=Icc (Real.exp (-a)) (1:ℝ)
  let C:=Ioi (1:ℝ)
  let F:=genPowerCosine H q n
  have hF := hI
  have hcut0 : 0<Real.exp (-a) := Real.exp_pos _
  have hcut1 : Real.exp (-a)≤1 := by linarith
  have hAB : A∪B=Ioc (0:ℝ) 1 := by
    ext y
    constructor
    · rintro (hy|hy)
      · exact ⟨hy.1,hy.2.le.trans hcut1⟩
      · exact ⟨hcut0.trans_le hy.1,hy.2⟩
    · intro hy
      by_cases h:y<Real.exp (-a)
      · exact Or.inl ⟨hy.1,h⟩
      · exact Or.inr ⟨le_of_not_gt h,hy.2⟩
  have hABC : (A∪B)∪C=Ioi (0:ℝ) := by
    rw [hAB]
    ext y
    constructor
    · rintro (hy|hy)
      · exact hy.1
      · exact (zero_lt_one : (0:ℝ)<1).trans (show (1:ℝ)<y from hy)
    · intro hy
      by_cases h:y≤1
      · exact Or.inl ⟨hy,h⟩
      · exact Or.inr (lt_of_not_ge h)
  have hdAB : Disjoint A B := Set.disjoint_left.mpr (fun _ hy hz=>not_lt_of_ge hz.1 hy.2)
  have hdABC : Disjoint (A∪B) C := by
    rw [hAB]
    exact Set.disjoint_left.mpr (fun _ hy hz=>not_lt_of_ge hy.2 hz)
  have h1 := setIntegral_union hdAB (show MeasurableSet B from measurableSet_Icc) hF.integrableOn
    (hF.integrableOn : IntegrableOn F B)
  have h2 := setIntegral_union hdABC (show MeasurableSet C from measurableSet_Ioi) hF.integrableOn
    (hF.integrableOn : IntegrableOn F C)
  have hCore := genPowerCosine_core_lower H q n hq hI a ha hcut hlower
  have hMid := genPowerCosine_mid_lower H q n hI a ha hEnv
  have hFar := genPowerCosine_far_lower H q n hn hI hFarEnv
  rw [genPowerCosine_half H q n he,←hABC,h2,h1]
  change _≤2*((∫ y in A,F y)+(∫ y in B,F y)+(∫ y in C,F y))
  change _≤∫ y in A,F y at hCore
  change _≤∫ y in B,F y at hMid
  change _≤∫ y in C,F y at hFar
  rw [show (2:ℝ)/((n:ℝ)-1)=2*(1/((n:ℝ)-1)) by ring]
  linarith only [hCore,hMid,hFar]

end SineLargePower
#print axioms SineLargePower.genPowerCosine_mid_lower
#print axioms SineLargePower.genPowerCosine_far_lower
#print axioms SineLargePower.genPowerCosine_lower
