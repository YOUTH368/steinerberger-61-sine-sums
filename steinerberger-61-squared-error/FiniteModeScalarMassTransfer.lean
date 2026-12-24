/- SPDX-License-Identifier: MIT -/
import FiniteModeScalarPowerTransfer
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace SingleModeSuperquadratic
open SineSquareTail Stein61Rate Stein61

def generalProfileTail (N : ℕ→ℕ) (H : ℝ→ℝ) (p δ : ℝ) (k : ℕ) : ℝ→ℝ :=
  (generalMicroWindow (N k) δ)ᶜ.indicator (fun y=>(N k:ℝ)* |H y|^p)

theorem generalProfile_power_integrable (H : ℝ→ℝ) (p C : ℝ) (hp : 1<p) (hH : Measurable H)
    (hProfile : ∀ y≠0,|H y|^p≤C*localLpEnvelope p y) :
    Integrable (fun y=>|H y|^p) := by
  apply ((localLpEnvelope_integrable p hp).const_mul C).mono'
  · exact (show Measurable (fun y=>|H y|^p) by fun_prop).aestronglyMeasurable
  · filter_upwards [volume.ae_ne (0:ℝ)] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact hProfile y hy

theorem generalProfileTail_integral_tendsto_zero (N : ℕ→ℕ) (hN : Tendsto N atTop atTop)
    (H : ℝ→ℝ) (p δ C : ℝ) (hp : 2<p) (hδ : 0<δ) (hC : 0≤C) (hH : Measurable H)
    (hProfile : ∀ y≠0,|H y|^p≤C*localLpEnvelope p y) :
    Tendsto (fun k=>∫ y,generalProfileTail N H p δ k y) atTop (𝓝 0) := by
  have hNδ := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hN).const_mul_atTop hδ
  have h := tendsto_integral_filter_of_dominated_convergence (μ:=volume) (l:=atTop)
    (F:=fun k=>generalProfileTail N H p δ k) (f:=fun _ : ℝ=>0)
    (fun y=>(C/δ)*localLpEnvelope (p-1) y)
  rw [integral_zero] at h
  apply h
  · exact Eventually.of_forall fun k=>by
      unfold generalProfileTail
      exact (Measurable.indicator (by fun_prop) measurableSet_Icc.compl).aestronglyMeasurable
  · filter_upwards [tendsto_atTop.1 hNδ 1] with k hk
    have hk' : 1≤(N k:ℝ)*δ := by simpa [Function.comp_def,mul_comm] using hk
    filter_upwards [volume.ae_ne (0:ℝ)] with y hy
    unfold generalProfileTail
    by_cases hyW : y∈generalMicroWindow (N k) δ
    · rw [indicator_of_notMem (show y∉(generalMicroWindow (N k) δ)ᶜ from fun h=>h hyW),norm_zero]
      have hh := localLpEnvelope_nonneg (p-1) y (by linarith)
      positivity
    · rw [indicator_of_mem (show y∈(generalMicroWindow (N k) δ)ᶜ from hyW),Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      have hN' : (N k:ℝ)*δ< |y| := by by_contra! h; exact hyW (abs_le.mp h)
      have hy1 : 1< |y| := by linarith
      have hy0 : 0< |y| := abs_pos.mpr hy
      have hP := hProfile y hy
      unfold localLpEnvelope
      rw [if_neg (not_le_of_gt hy1)]
      unfold localLpEnvelope at hP
      rw [if_neg (not_le_of_gt hy1)] at hP
      calc
        _ ≤ (N k:ℝ)*(C* |y|^(-p)) := mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg _)
        _ ≤ (|y|/δ)*(C* |y|^(-p)) := mul_le_mul_of_nonneg_right ((le_div_iff₀ hδ).2 hN'.le) (by positivity)
        _ = _ := by
          have he : |y| * |y|^(-p)=|y|^(-(p-1)) := by
            nth_rw 1 [←Real.rpow_one |y|]
            rw [←Real.rpow_add hy0]
            congr 1
            ring
          rw [←he]
          ring
  · exact (localLpEnvelope_integrable (p-1) (by linarith)).const_mul _
  · apply Eventually.of_forall
    intro y
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0)).congr'
    filter_upwards [tendsto_atTop.1 hNδ |y|] with k hk
    have hw : y∈generalMicroWindow (N k) δ := abs_le.mp (by simpa [Function.comp_def,mul_comm] using hk)
    unfold generalProfileTail
    exact (indicator_of_notMem (show y∉(generalMicroWindow (N k) δ)ᶜ from fun h=>h hw) (fun z=>(N k:ℝ)* |H z|^p)).symm

def generalCutActual (N : ℕ→ℕ) (S : ℕ→ℝ→ℝ) (p δ : ℝ) (k : ℕ) : ℝ→ℝ :=
    (generalMicroWindow (N k) δ).indicator (fun y=>|S k y|^p)
def generalCutProfile (N : ℕ→ℕ) (H : ℝ→ℝ) (p δ : ℝ) (k : ℕ) : ℝ→ℝ :=
    (generalMicroWindow (N k) δ).indicator (fun y=>|H y|^p)

/-- The actual local mass first correction from uniform scalar expansion
and profile envelope, allowing arbitrary residue-class subsequences. -/
theorem general_localMass_first_correction
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (H B : ℝ→ℝ) (S : ℕ→ℝ→ℝ)
    (p δ C K : ℝ) (hp : 2<p) (hδ : 0<δ) (hδ2 : δ≤1/2) (hC : 0≤C) (hK : 0<K)
    (hH : Measurable H) (hS : ∀ k, Measurable (S k))
    (hProfile : ∀ y≠0, |H y|^(p-1)≤C*localLpEnvelope (p-1) y)
    (hProfileP : ∀ y≠0, |H y|^p≤C*localLpEnvelope p y)
    (hUniform : ∀ k,2≤N k→∀ y≠0,|y|≤(N k:ℝ)*δ→|S k y-H y|≤K/(N k:ℝ))
    (hPoint : ∀ y≠0,Tendsto (fun k=>(N k:ℝ)*(S k y-H y)) atTop (𝓝 (B y))) :
    Tendsto (fun k=>(N k:ℝ)*((∫ y,generalCutActual N S p δ k y)-(∫ y,|H y|^p))) atTop
      (𝓝 (∫ y,(p* |H y|^(p-2)*H y)*B y)) := by
  have h := general_truncatedPowerCorrection_integral_tendsto N hN H B S p δ C K hp hδ hδ2 hC hK hH hS hProfile hUniform hPoint
  have hTail := generalProfileTail_integral_tendsto_zero N hN H p δ C hp hδ hC hH hProfileP
  have hT := h.sub hTail
  rw [sub_zero] at hT
  apply hT.congr'
  filter_upwards [tendsto_atTop.1 hN 2] with k hk
  have hP := generalProfile_power_integrable H p C (by linarith) hH hProfileP
  have hs : MeasurableSet (generalMicroWindow (N k) δ) := measurableSet_Icc
  have hPcut : Integrable (generalCutProfile N H p δ k) volume := hP.indicator hs
  have hCorr : Integrable (generalTruncatedCorrection N H S p δ k) := by
    apply ((localLpEnvelope_integrable (p-1) (by linarith)).const_mul (p*K*(2:ℝ)^(p-1)*(C+K^(p-1)))).mono'
    · unfold generalTruncatedCorrection
      exact (Measurable.indicator (by have hh:=hS k; fun_prop) hs).aestronglyMeasurable
    · filter_upwards [volume.ae_ne (0:ℝ)] with y hy
      unfold generalTruncatedCorrection
      by_cases hw : y∈generalMicroWindow (N k) δ
      · rw [indicator_of_mem hw,Real.norm_eq_abs]
        have hW : |y|≤(N k:ℝ)*δ := abs_le.mpr hw
        have hW' : |y|≤(N k:ℝ)/2 := hW.trans (by
          have := mul_le_mul_of_nonneg_left hδ2 (Nat.cast_nonneg (N k) : 0≤(N k:ℝ))
          linarith)
        exact general_scaledPowerCorrection_envelope p (H y) (S k y) C K y hp hC hK (N k) hk hy hW' (hProfile y hy) (hUniform k hk y hy hW)
      · rw [indicator_of_notMem hw,norm_zero]
        have hE := localLpEnvelope_nonneg (p-1) y (by linarith)
        positivity
  have hEq : generalCutActual N S p δ k = fun y=>(N k:ℝ)⁻¹*generalTruncatedCorrection N H S p δ k y+generalCutProfile N H p δ k y := by
    funext y
    unfold generalCutActual generalTruncatedCorrection generalCutProfile
    by_cases hw : y∈generalMicroWindow (N k) δ
    · simp only [indicator_of_mem hw]
      have h0 : (N k:ℝ)≠0 := by exact_mod_cast (by omega : N k≠0)
      field_simp
      ring
    · simp [indicator_of_notMem hw]
  have hA : Integrable (generalCutActual N S p δ k) := by
    rw [hEq]
    exact (hCorr.const_mul _).add hPcut
  have hE : generalTruncatedCorrection N H S p δ k = fun y=>(N k:ℝ)*(generalCutActual N S p δ k y-generalCutProfile N H p δ k y) := by
    funext y
    unfold generalTruncatedCorrection generalCutActual generalCutProfile
    by_cases h : y∈generalMicroWindow (N k) δ
    · simp [indicator_of_mem h]
    · simp [indicator_of_notMem h]
  rw [hE,integral_const_mul,integral_sub hA hPcut]
  unfold generalProfileTail generalCutProfile
  rw [integral_indicator hs.compl,integral_const_mul,integral_indicator hs]
  have hComp := integral_add_compl (μ:=volume) hs hP
  linarith [congrArg (fun x=>(N k:ℝ)*x) hComp]

#print axioms general_localMass_first_correction
end SingleModeSuperquadratic
