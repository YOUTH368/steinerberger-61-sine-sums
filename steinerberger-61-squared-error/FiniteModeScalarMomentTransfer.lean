/- SPDX-License-Identifier: MIT -/
import FiniteModeScalarMassTransfer
import SingleModeActualFirstMoment
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace SingleModeSuperquadratic
open SineSquareTail Stein61Rate Stein61

theorem general_scaledMoment_envelope (p a b C K y : ℝ) (hp : 2<p) (hC : 0≤C) (hK : 0<K)
    (n : ℕ) (hn : 2≤n) (hy : y≠0) (hyN : |y|≤(n:ℝ)/2)
    (hProfile : |a|^p≤C*localLpEnvelope p y) (hApprox : |b-a|≤K/(n:ℝ)) :
    |y| * |b|^p≤(2:ℝ)^p*(C+K^p)*(localLpEnvelope p y+localLpEnvelope (p-1) y) := by
  have hn0 : 0<(n:ℝ) := by positivity
  have hb : |b|≤|a|+K/(n:ℝ) := by
    have h := (abs_sub_abs_le_abs_sub b a).trans hApprox
    linarith
  have hPow := (Real.rpow_le_rpow (abs_nonneg b) hb (by linarith : 0≤p)).trans
    (add_rpow_le_two_rpow_sum |a| (K/(n:ℝ)) p (abs_nonneg _) (by positivity) (by linarith))
  have hE := localLpEnvelope_nonneg p y (by linarith)
  have hE' := localLpEnvelope_nonneg (p-1) y (by linarith)
  have h1 := singleMode_weightedEnvelope_le p y hp
  have h2 : |y| *(K/(n:ℝ))^p≤K^p*localLpEnvelope (p-1) y := by
    rw [Real.div_rpow hK.le hn0.le,div_eq_mul_inv,←Real.rpow_neg hn0.le]
    have h3 : |y| *(n:ℝ)^(-p)≤(n:ℝ)^(1-p) := by
      calc
        _ ≤ (n:ℝ)*(n:ℝ)^(-p) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by nth_rw 1 [←Real.rpow_one (n:ℝ)]; rw [←Real.rpow_add hn0,sub_eq_add_neg]
    rw [←mul_assoc,mul_comm |y| _,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h3.trans (reciprocal_power_le_profile_envelope p y hp hy n hn hyN)) (by positivity)
  calc
    _ ≤ |y| *((2:ℝ)^p*(|a|^p+(K/(n:ℝ))^p)) := mul_le_mul_of_nonneg_left hPow (abs_nonneg _)
    _ = (2:ℝ)^p*(|y| *|a|^p+|y| *(K/(n:ℝ))^p) := by ring
    _ ≤ (2:ℝ)^p*(C*(localLpEnvelope p y+localLpEnvelope (p-1) y)+K^p*localLpEnvelope (p-1) y) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add _ h2
      calc
        _ ≤ |y| *(C*localLpEnvelope p y) := mul_le_mul_of_nonneg_left hProfile (abs_nonneg _)
        _ = C*(|y| *localLpEnvelope p y) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hC
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [Real.rpow_nonneg hK.le p,mul_nonneg (Real.rpow_nonneg hK.le p) hE]

def generalMomentIntegrand (N : ℕ→ℕ) (S : ℕ→ℝ→ℝ) (p δ : ℝ) (k : ℕ) : ℝ→ℝ :=
  (generalMicroWindow (N k) δ).indicator (fun y=>|y| * |S k y|^p)

/-- A cutoff on the microscopic first moment and an optional exterior
cutoff. The latter tends to zero for every fixed positive macroscopic
distance ε from the root. -/
def generalMomentFiltered (N : ℕ→ℕ) (S : ℕ→ℝ→ℝ) (p δ : ℝ) (ε : Option ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  match ε with
  | none => generalMomentIntegrand N S p δ k y
  | some e => if |y|≥(N k:ℝ)*e then generalMomentIntegrand N S p δ k y else 0

theorem general_localMoment_tendsto
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (H B : ℝ→ℝ) (S : ℕ→ℝ→ℝ)
    (p δ C K : ℝ) (hp : 2<p) (hδ : 0<δ) (hδ2 : δ≤1/2) (hC : 0≤C) (hK : 0<K)
    (hS : ∀ k, Measurable (S k))
    (hProfile : ∀ y≠0, |H y|^p≤C*localLpEnvelope p y)
    (hUniform : ∀ k,2≤N k→∀ y≠0,|y|≤(N k:ℝ)*δ→|S k y-H y|≤K/(N k:ℝ))
    (hPoint : ∀ y≠0,Tendsto (fun k=>(N k:ℝ)*(S k y-H y)) atTop (𝓝 (B y)))
    (ε : Option ℝ) (hε : ∀ e,ε=some e→0<e) :
    Tendsto (fun k=>∫ y,generalMomentFiltered N S p δ ε k y) atTop
      (𝓝 (match ε with | none=>∫ y,|y| * |H y|^p | some _=>0)) := by
  let D := (2:ℝ)^p*(C+K^p)
  let lim : ℝ→ℝ := match ε with | none=>fun y=>|y| * |H y|^p | some _=>fun _=>0
  have hD : Tendsto (fun k=>∫ y,generalMomentFiltered N S p δ ε k y) atTop (𝓝 (∫ y,lim y)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun y=>D*(localLpEnvelope p y+localLpEnvelope (p-1) y))
    · apply Eventually.of_forall
      intro k
      have hm : Measurable (generalMomentIntegrand N S p δ k) := by
        unfold generalMomentIntegrand
        exact (Measurable.indicator (by have h := hS k; fun_prop) measurableSet_Icc)
      cases ε with
      | none => exact hm.aestronglyMeasurable
      | some e =>
        unfold generalMomentFiltered
        exact (Measurable.ite (measurableSet_le measurable_const (by fun_prop)) hm measurable_const).aestronglyMeasurable
    · filter_upwards [tendsto_atTop.1 hN 2] with k hk
      filter_upwards [volume.ae_ne (0:ℝ)] with y hy
      have hE := localLpEnvelope_nonneg p y (by linarith)
      have hE' := localLpEnvelope_nonneg (p-1) y (by linarith)
      have hD0 : 0≤D*(localLpEnvelope p y+localLpEnvelope (p-1) y) := by unfold D; positivity
      have hb : ‖generalMomentIntegrand N S p δ k y‖≤D*(localLpEnvelope p y+localLpEnvelope (p-1) y) := by
        unfold generalMomentIntegrand
        by_cases hw : y∈generalMicroWindow (N k) δ
        · rw [indicator_of_mem hw,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
          have hw' : |y|≤(N k:ℝ)*δ := abs_le.mpr hw
          have hw'' : |y|≤(N k:ℝ)/2 := hw'.trans (by
            have hh := mul_le_mul_of_nonneg_left hδ2 (show 0≤(N k:ℝ) from Nat.cast_nonneg _)
            linarith)
          exact general_scaledMoment_envelope p (H y) (S k y) C K y hp hC hK (N k) hk hy hw'' (hProfile y hy) (hUniform k hk y hy hw')
        · rw [indicator_of_notMem hw,norm_zero]
          exact hD0
      cases ε with
      | none => exact hb
      | some e =>
        change ‖(if |y|≥(N k:ℝ)*e then generalMomentIntegrand N S p δ k y else 0)‖≤_
        split_ifs
        · exact hb
        · simpa using hD0
    · exact ((localLpEnvelope_integrable p (by linarith)).add (localLpEnvelope_integrable (p-1) (by linarith))).const_mul _
    · filter_upwards [volume.ae_ne (0:ℝ)] with y hy
      cases ε with
      | none =>
        have hNr := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hN
        have hd := (hPoint y hy).div_atTop hNr
        have h0 : Tendsto (fun k=>S k y-H y) atTop (𝓝 0) := by
          apply hd.congr'
          filter_upwards [tendsto_atTop.1 hN 1] with k hk
          have hne : (N k:ℝ)≠0 := by exact_mod_cast (by omega : N k≠0)
          exact mul_div_cancel_left₀ _ hne
        have hX : Tendsto (fun k=>S k y) atTop (𝓝 (H y)) := by simpa only [sub_add_cancel,zero_add] using h0.add_const (H y)
        have ht := ((Real.continuousAt_rpow_const (|H y|) p (Or.inr (by linarith))).tendsto.comp hX.abs).const_mul |y|
        apply ht.congr'
        have hNδ := hNr.const_mul_atTop hδ
        filter_upwards [tendsto_atTop.1 hNδ |y|] with k hk
        have hk' : |y|≤(N k:ℝ)*δ := by simpa [Function.comp_def,mul_comm] using hk
        have hw : y∈generalMicroWindow (N k) δ := abs_le.mp hk'
        unfold generalMomentFiltered generalMomentIntegrand
        exact (indicator_of_mem hw (fun z=>|z| * |S k z|^p)).symm
      | some e =>
        have he := hε e rfl
        have hNe := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hN).const_mul_atTop he
        apply (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0)).congr'
        filter_upwards [tendsto_atTop.1 hNe (|y|+1)] with k hk
        have hh : |y|+1≤(N k:ℝ)*e := by simpa [Function.comp_def,mul_comm] using hk
        have hk' : |y|<(N k:ℝ)*e := by linarith
        simp [generalMomentFiltered,not_le.mpr hk']
  cases ε <;> simpa [lim] using hD

#print axioms general_localMoment_tendsto
end SingleModeSuperquadratic
