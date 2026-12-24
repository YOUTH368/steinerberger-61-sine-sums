/- SPDX-License-Identifier: MIT -/
import ActualQuarticInfiniteExpansion
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter Finset
open scoped Topology BigOperators Interval
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61AlmostEverywhere

def quartetScaledDiff (n : ℕ) (m : QuartetIndex) (ψ : ℝ→ℝ) : ℝ :=
    (n:ℝ)*(quartetDensityTest n m ψ-quartetAtomTest m ψ)
def quarticActualScaledDiff (n : ℕ) (ψ : ℝ→ℝ) : ℝ :=
    (n:ℝ)*(actualQuarticDensityTest n ψ-actualQuarticAtomTest ψ)
def quarticPrefixScaledDiff (n M : ℕ) (ψ : ℝ→ℝ) : ℝ :=
    (n:ℝ)*(actualQuarticPrefixDensityTest n M ψ-actualQuarticPrefixAtomTest M ψ)

theorem quartetDensity_tendsto_of_bound (m : QuartetIndex) (ψ : ℝ→ℝ) (D : ℝ)
    (hB : ∀ n≥2,|quartetScaledDiff n m ψ|≤D) :
    Tendsto (fun n=>quartetDensityTest n m ψ) atTop (𝓝 (quartetAtomTest m ψ)) := by
  rw [←tendsto_sub_nhds_zero_iff,tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (g:=fun n : ℕ=>D/(n:ℝ)) (Eventually.of_forall fun _=>norm_nonneg _)
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hnR : 0<(n:ℝ) := by positivity
    have h := hB n hn
    unfold quartetScaledDiff at h
    rw [abs_mul,abs_of_pos hnR] at h
    rw [Real.norm_eq_abs]
    apply (le_div_iff₀ hnR).2
    simpa only [mul_comm] using h
  · exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))

/-- Exact finite-prefix atom identity, identified by uniqueness of the
actual weak limit; no reconstruction or identification of a different
rational atom profile is used. -/
theorem quartetPrefix_atom_eq_of_bound (M : ℕ) (ψ : ℝ→ℝ) (hc : Continuous ψ)
    (hper : Function.Periodic ψ 1) (hb : ∀ x, |ψ x|≤1)
    (D : QuartetIndex→ℝ) (hB : ∀ n≥2,∀ m,|quartetScaledDiff n m ψ|≤D m) :
    actualQuarticPrefixAtomTest M ψ=∑ m∈quartetBox M,quarticActualCoeff m*quartetAtomTest m ψ := by
  have hActual := centeredErrorPrefix_cycle_tendsto M 4 (by norm_num) ψ hc hper 1 (by norm_num) hb
  have hA : Tendsto (fun n=>actualQuarticPrefixDensityTest n M ψ) atTop (𝓝 (actualQuarticPrefixAtomTest M ψ)) := by
    simpa only [actualQuarticPrefixDensityTest,actualQuarticPrefixAtomTest,Real.rpow_ofNat] using hActual
  have hTuple := tendsto_finsetSum (quartetBox M) (fun m _=>
    (quartetDensity_tendsto_of_bound m ψ (D m) (fun n hn=>hB n hn m)).const_mul (quarticActualCoeff m))
  have hT : Tendsto (fun n=>actualQuarticPrefixDensityTest n M ψ) atTop
      (𝓝 (∑ m∈quartetBox M,quarticActualCoeff m*quartetAtomTest m ψ)) := by
    apply hTuple.congr'
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    exact (quartetPrefix_density_eq n M hn ψ hc.measurable hb).symm
  exact tendsto_nhds_unique hA hT

theorem quartetScaledDiff_summable (n : ℕ) (_hn : 2≤n) (ψ : ℝ→ℝ)
    (D : QuartetIndex→ℝ) (hD : Summable (fun m=>quarticActualCoeff m*D m))
    (hB : ∀ m,|quartetScaledDiff n m ψ|≤D m) :
    Summable (fun m=>quarticActualCoeff m*quartetScaledDiff n m ψ) := by
  apply hD.of_norm_bounded
  intro m
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (quarticActualCoeff_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hB m) (quarticActualCoeff_nonneg _)

/-- Absolute summability of the actual rational atom's tuple expansion and
identification of its countable sum, using the existing unconditional
prefix-to-rational weak-limit theorem. -/
theorem quartetFull_atom_eq_of_bound (ψ : ℝ→ℝ) (hc : Continuous ψ) (hper : Function.Periodic ψ 1)
    (hb : ∀ x, |ψ x|≤1) (D : QuartetIndex→ℝ)
    (hD : Summable (fun m=>quarticActualCoeff m*D m))
    (hB : ∀ n≥2,∀ m,|quartetScaledDiff n m ψ|≤D m) :
    Summable (fun m=>quarticActualCoeff m*quartetAtomTest m ψ) ∧
    actualQuarticAtomTest ψ=∑' m : QuartetIndex,quarticActualCoeff m*quartetAtomTest m ψ := by
  have hd := (quartetFull_density_eq 2 (by norm_num) ψ hc.measurable hb).1
  have he := quartetScaledDiff_summable 2 (by norm_num) ψ D hD (hB 2 (by norm_num))
  have hs : Summable (fun m=>quarticActualCoeff m*quartetAtomTest m ψ) := by
    have h := hd.sub (he.div_const 2)
    apply h.congr
    intro m
    unfold quartetScaledDiff
    ring
  refine ⟨hs,?_⟩
  have hA := actual_prefix_weak_limits_tendsto 4 (by norm_num) ψ 1 (by norm_num) hb
  have hActual : Tendsto (fun M=>actualQuarticPrefixAtomTest M ψ) atTop (𝓝 (actualQuarticAtomTest ψ)) := by
    simpa only [actualQuarticPrefixAtomTest,actualQuarticAtomTest,Real.rpow_ofNat] using hA
  have hTuple := hs.hasSum.comp quartetBox_tendsto
  change Tendsto (fun M=>∑ m∈quartetBox M,quarticActualCoeff m*quartetAtomTest m ψ) atTop
    (𝓝 (∑' m,quarticActualCoeff m*quartetAtomTest m ψ)) at hTuple
  simp_rw [←quartetPrefix_atom_eq_of_bound _ ψ hc hper hb D hB] at hTuple
  exact tendsto_nhds_unique hActual hTuple

theorem quarticActualScaledDiff_eq_tsum (n : ℕ) (hn : 2≤n) (ψ : ℝ→ℝ) (hc : Continuous ψ)
    (hper : Function.Periodic ψ 1) (hb : ∀ x, |ψ x|≤1) (D : QuartetIndex→ℝ)
    (hD : Summable (fun m=>quarticActualCoeff m*D m))
    (hB : ∀ n≥2,∀ m,|quartetScaledDiff n m ψ|≤D m) :
    quarticActualScaledDiff n ψ=∑' m : QuartetIndex,quarticActualCoeff m*quartetScaledDiff n m ψ := by
  obtain ⟨hds,hd⟩ := quartetFull_density_eq n hn ψ hc.measurable hb
  obtain ⟨has,ha⟩ := quartetFull_atom_eq_of_bound ψ hc hper hb D hD hB
  unfold quarticActualScaledDiff
  rw [hd,ha,←Summable.tsum_sub hds has,←tsum_mul_left]
  apply tsum_congr
  intro m
  unfold quartetScaledDiff
  ring

theorem quarticPrefixScaledDiff_eq_sum (n M : ℕ) (hn : 2≤n) (ψ : ℝ→ℝ) (hc : Continuous ψ)
    (hper : Function.Periodic ψ 1) (hb : ∀ x, |ψ x|≤1) (D : QuartetIndex→ℝ)
    (hB : ∀ n≥2,∀ m,|quartetScaledDiff n m ψ|≤D m) :
    quarticPrefixScaledDiff n M ψ=∑ m∈quartetBox M,quarticActualCoeff m*quartetScaledDiff n m ψ := by
  unfold quarticPrefixScaledDiff
  rw [quartetPrefix_density_eq n M hn ψ hc.measurable hb,quartetPrefix_atom_eq_of_bound M ψ hc hper hb D hB,←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  unfold quartetScaledDiff
  ring

/-- Infinite tuple majorant tail, independent of the sample and test. -/
def quarticMajorantTail (D : QuartetIndex→ℝ) (M : ℕ) : ℝ :=
    ∑' m : QuartetIndex, if m∈quartetBox M then 0 else quarticActualCoeff m*D m

theorem quartic_tsum_tail_eq {f : QuartetIndex→ℝ} (hf : Summable f) (M : ℕ) :
    (∑' m,if m∈quartetBox M then 0 else f m)=∑' m,f m-∑ m∈quartetBox M,f m := by
  classical
  let a (m : QuartetIndex) := if m∈quartetBox M then f m else 0
  let b (m : QuartetIndex) := if m∈quartetBox M then 0 else f m
  have ha : Summable a := summable_of_ne_finset_zero (s:=quartetBox M) (fun m hm=>by simp [a,hm])
  have hb : Summable b := by
    apply hf.norm.of_norm_bounded
    intro m
    by_cases h : m∈quartetBox M <;> simp [b,h]
  have he : (fun m=>a m+b m)=f := by
    funext m
    by_cases h : m∈quartetBox M <;> simp [a,b,h]
  have hA : (∑' m,a m)=∑ m∈quartetBox M,f m := by
    rw [tsum_eq_sum (s:=quartetBox M) (fun m hm=>by simp [a,hm])]
    apply Finset.sum_congr rfl
    intro m hm
    simp [a,hm]
  have hh := Summable.tsum_add ha hb
  rw [he,hA] at hh
  unfold b at hh
  linarith

theorem quarticMajorantTail_tendsto (D : QuartetIndex→ℝ)
    (hD : Summable (fun m=>quarticActualCoeff m*D m)) :
    Tendsto (quarticMajorantTail D) atTop (𝓝 0) := by
  have hc : Tendsto (fun _ : ℕ=>∑' m,quarticActualCoeff m*D m) atTop (𝓝 (∑' m,quarticActualCoeff m*D m)) := tendsto_const_nhds
  have h := hc.sub (hD.hasSum.comp quartetBox_tendsto)
  rw [sub_self] at h
  apply h.congr'
  exact Eventually.of_forall fun M=>(quartic_tsum_tail_eq hD M).symm

/-- Actual uniform-in-n and test scaled cutoff error, controlled by one
summable quartet majorant supplied by the actual tuple theorem. -/
theorem actualQuartic_scaled_cutoff_bound (n M : ℕ) (hn : 2≤n) (ψ : ℝ→ℝ) (hc : Continuous ψ)
    (hper : Function.Periodic ψ 1) (hb : ∀ x, |ψ x|≤1) (D : QuartetIndex→ℝ)
    (hD : Summable (fun m=>quarticActualCoeff m*D m))
    (hB : ∀ n≥2,∀ m,|quartetScaledDiff n m ψ|≤D m) :
    |quarticActualScaledDiff n ψ-quarticPrefixScaledDiff n M ψ|≤quarticMajorantTail D M := by
  let f (m : QuartetIndex) := quarticActualCoeff m*quartetScaledDiff n m ψ
  let g (m : QuartetIndex) := quarticActualCoeff m*D m
  have hs : Summable f := quartetScaledDiff_summable n hn ψ D hD (hB n hn)
  have hF : ∀ m,‖f m‖≤g m := by
    intro m
    unfold f g
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (quarticActualCoeff_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hB n hn m) (quarticActualCoeff_nonneg _)
  let fTail (m : QuartetIndex) := if m∈quartetBox M then 0 else f m
  let gTail (m : QuartetIndex) := if m∈quartetBox M then 0 else g m
  have hTailBound : ∀ m, ‖fTail m‖≤gTail m := by
    intro m
    unfold fTail gTail
    split_ifs
    · simp
    · exact hF m
  have hgTail : Summable gTail := by
    apply hD.norm.of_norm_bounded
    intro m
    unfold gTail g
    split_ifs
    · exact (norm_zero).trans_le (norm_nonneg _)
    · exact le_rfl
  have hfTail : Summable fTail := hgTail.of_norm_bounded hTailBound
  rw [quarticActualScaledDiff_eq_tsum n hn ψ hc hper hb D hD hB,
    quarticPrefixScaledDiff_eq_sum n M hn ψ hc hper hb D hB]
  change |(∑' m,f m)-∑ m∈quartetBox M,f m|≤∑' m,gTail m
  rw [←quartic_tsum_tail_eq hs M]
  change ‖∑' m,fTail m‖≤_
  exact (norm_tsum_le_tsum_norm hfTail.norm).trans (hfTail.norm.tsum_le_tsum hTailBound hgTail)

#print axioms quartetPrefix_atom_eq_of_bound
#print axioms quartetFull_atom_eq_of_bound
#print axioms quarticActualScaledDiff_eq_tsum
#print axioms actualQuartic_scaled_cutoff_bound
#print axioms quarticMajorantTail_tendsto
end SineSquareTail
