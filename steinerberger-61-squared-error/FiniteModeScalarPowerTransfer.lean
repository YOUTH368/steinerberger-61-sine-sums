/- SPDX-License-Identifier: MIT -/
import OneModePowerMassDCT
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped Topology
namespace SingleModeSuperquadratic
open SineSquareTail Stein61Rate Stein61

/-- Abstract first-order chain rule with an arbitrary divergent natural
scale (in particular a residue-class subsequence). -/
theorem general_scaledPowerCorrection_tendsto (p a B : ℝ) (hp : 1<p)
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (b : ℕ→ℝ)
    (h : Tendsto (fun k=>(N k:ℝ)*(b k-a)) atTop (𝓝 B)) :
    Tendsto (fun k=>(N k:ℝ)*(|b k|^p-|a|^p)) atTop
      (𝓝 ((p* |a|^(p-2)*a)*B)) := by
  have hnR := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hN
  have hdiv := h.div_atTop hnR
  have hX0 : Tendsto (fun k=>b k-a) atTop (𝓝 0) := by
    apply hdiv.congr'
    filter_upwards [tendsto_atTop.1 hN 1] with k hk
    have h0 : (N k:ℝ)≠0 := by exact_mod_cast (by omega : N k≠0)
    exact mul_div_cancel_left₀ _ h0
  have hX : Tendsto b atTop (𝓝 a) := by simpa only [sub_add_cancel,zero_add] using hX0.add_const a
  let d := p* |a|^(p-2)*a
  let R (k : ℕ) := |b k|^p-|a|^p-(b k-a)*d
  have hR : R =o[atTop] (fun k=>b k-a) := by
    have h' := (hasDerivAt_abs_rpow a hp).isLittleO.comp_tendsto hX
    simpa only [Function.comp_def,smul_eq_mul,R,d] using h'
  have hquot := hR.tendsto_div_nhds_zero
  have hprod := hquot.mul h
  rw [zero_mul] at hprod
  have hscaled : Tendsto (fun k : ℕ=>(N k:ℝ)*R k) atTop (𝓝 0) := by
    apply hprod.congr'
    filter_upwards [hR.eventually_mul_div_cancel] with k hk
    change R k/(b k-a)*(b k-a)=R k at hk
    change (R k/(b k-a))*((N k:ℝ)*(b k-a))=(N k:ℝ)*R k
    rw [mul_comm (N k:ℝ),←mul_assoc,hk,mul_comm]
  have hsum := hscaled.add (h.mul_const d)
  simp only [zero_add] at hsum
  change Tendsto _ atTop (𝓝 (d*B))
  rw [mul_comm d B]
  apply hsum.congr'
  exact Eventually.of_forall fun k=>by unfold R; ring

/-- Moving half-cell pointwise power-correction domination for arbitrary
local scalar profiles; the majorant is integrable when p>2. -/
theorem general_scaledPowerCorrection_envelope (p a b C K y : ℝ) (hp : 2<p) (_hC : 0≤C) (hK : 0<K)
    (n : ℕ) (hn : 2≤n) (hy : y≠0) (hyN : |y|≤(n:ℝ)/2)
    (hProfile : |a|^(p-1)≤C*localLpEnvelope (p-1) y)
    (hApprox : |b-a|≤K/(n:ℝ)) :
    |(n:ℝ)*(|b|^p-|a|^p)|≤p*K*(2:ℝ)^(p-1)*(C+K^(p-1))*localLpEnvelope (p-1) y := by
  have hn0 : 0<(n:ℝ) := by positivity
  let R := |a|+K/(n:ℝ)
  have hR : 0≤R := by unfold R; positivity
  have ha : |a|≤R := le_add_of_nonneg_right (by positivity)
  have hb : |b|≤R := by
    have hc := (abs_sub_abs_le_abs_sub b a).trans hApprox
    unfold R
    linarith
  have hd : abs (|b|-|a|)≤K/(n:ℝ) := (abs_abs_sub_abs_le_abs_sub b a).trans hApprox
  have hdiff := SuperquadraticMixing.rpow_difference_le (by linarith : 1≤p)
    ⟨abs_nonneg _,hb⟩ ⟨abs_nonneg _,ha⟩
  have hrpow := add_rpow_le_two_rpow_sum |a| (K/(n:ℝ)) (p-1) (abs_nonneg _) (by positivity) (by linarith)
  have hE := reciprocal_power_le_profile_envelope p y hp hy n hn hyN
  have hKpow : 0≤K^(p-1) := Real.rpow_nonneg hK.le _
  have hKterm : (K/(n:ℝ))^(p-1)≤K^(p-1)*localLpEnvelope (p-1) y := by
    rw [Real.div_rpow hK.le hn0.le,div_eq_mul_inv,←Real.rpow_neg hn0.le,
      show -(p-1)=1-p by ring]
    exact mul_le_mul_of_nonneg_left hE hKpow
  rw [abs_mul,abs_of_pos hn0]
  calc
    _ ≤ (n:ℝ)*(p*R^(p-1)*(K/(n:ℝ))) := mul_le_mul_of_nonneg_left
      (hdiff.trans (mul_le_mul_of_nonneg_left hd (by positivity))) hn0.le
    _ = p*K*R^(p-1) := by field_simp [hn0.ne']
    _ ≤ p*K*((2:ℝ)^(p-1)*(|a|^(p-1)+(K/(n:ℝ))^(p-1))) :=
      mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ ≤ p*K*((2:ℝ)^(p-1)*(C*localLpEnvelope (p-1) y+
        K^(p-1)*localLpEnvelope (p-1) y)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hProfile hKterm) (by positivity)) (by positivity)
    _ = _ := by ring

def generalMicroWindow (n : ℕ) (δ : ℝ) : Set ℝ := Icc (-((n:ℝ)*δ)) ((n:ℝ)*δ)
def generalTruncatedCorrection (N : ℕ→ℕ) (H : ℝ→ℝ) (S : ℕ→ℝ→ℝ) (p δ : ℝ) (k : ℕ) : ℝ→ℝ :=
    (generalMicroWindow (N k) δ).indicator (fun y=>(N k:ℝ)*(|S k y|^p-|H y|^p))

/-- General finite-mode mass-correction DCT, valid for a residue-class
scale N(k). The actual kernel expansion and profile envelope are explicit
inputs, not conclusions. -/
theorem general_truncatedPowerCorrection_integral_tendsto
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (H B : ℝ→ℝ) (S : ℕ→ℝ→ℝ)
    (p δ C K : ℝ) (hp : 2<p) (hδ : 0<δ) (hδ2 : δ≤1/2) (hC : 0≤C) (hK : 0<K)
    (hH : Measurable H) (hS : ∀ k, Measurable (S k))
    (hProfile : ∀ y≠0, |H y|^(p-1)≤C*localLpEnvelope (p-1) y)
    (hUniform : ∀ k,2≤N k→∀ y≠0,|y|≤(N k:ℝ)*δ→|S k y-H y|≤K/(N k:ℝ))
    (hPoint : ∀ y≠0,Tendsto (fun k=>(N k:ℝ)*(S k y-H y)) atTop (𝓝 (B y))) :
    Tendsto (fun k=>∫ y,generalTruncatedCorrection N H S p δ k y) atTop
      (𝓝 (∫ y,(p* |H y|^(p-2)*H y)*B y)) := by
  let D := p*K*(2:ℝ)^(p-1)*(C+K^(p-1))
  apply tendsto_integral_filter_of_dominated_convergence (fun y=>D*localLpEnvelope (p-1) y)
  · apply Eventually.of_forall
    intro k
    unfold generalTruncatedCorrection
    exact (Measurable.indicator (by have hh := hS k; fun_prop) measurableSet_Icc).aestronglyMeasurable
  · filter_upwards [tendsto_atTop.1 hN 2] with k hk
    filter_upwards [volume.ae_ne (0:ℝ)] with y hy
    unfold generalTruncatedCorrection
    by_cases hw : y∈generalMicroWindow (N k) δ
    · rw [indicator_of_mem hw,Real.norm_eq_abs]
      have hW : |y|≤(N k:ℝ)*δ := abs_le.mpr hw
      have hW' : |y|≤(N k:ℝ)/2 := hW.trans (by
        have := mul_le_mul_of_nonneg_left hδ2 (Nat.cast_nonneg (N k) : 0≤(N k:ℝ))
        linarith)
      exact general_scaledPowerCorrection_envelope p (H y) (S k y) C K y hp hC hK (N k) hk hy hW' (hProfile y hy) (hUniform k hk y hy hW)
    · rw [indicator_of_notMem hw,norm_zero]
      unfold D
      have h := localLpEnvelope_nonneg (p-1) y (by linarith)
      positivity
  · exact (localLpEnvelope_integrable (p-1) (by linarith)).const_mul _
  · filter_upwards [volume.ae_ne (0:ℝ)] with y hy
    apply (general_scaledPowerCorrection_tendsto p (H y) (B y) (by linarith) N hN (fun k=>S k y) (hPoint y hy)).congr'
    have hNδ := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hN).const_mul_atTop hδ
    filter_upwards [tendsto_atTop.1 hNδ |y|] with k hk
    have hk' : |y|≤(N k:ℝ)*δ := by simpa [Function.comp_def,mul_comm] using hk
    have hw : y∈generalMicroWindow (N k) δ := abs_le.mp hk'
    unfold generalTruncatedCorrection
    exact (indicator_of_mem hw (fun z : ℝ=>(N k:ℝ)*(|S k z|^p-|H z|^p))).symm

#print axioms general_scaledPowerCorrection_tendsto
#print axioms general_truncatedPowerCorrection_integral_tendsto
end SingleModeSuperquadratic
