/- SPDX-License-Identifier: MIT -/
import QuarticTupleCommonError
import ActualPDensityTransfer
import GeneralLpAtomLimit
import Mathlib.Algebra.BigOperators.Ring.Finset
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter Finset
open scoped Topology BigOperators Interval ENNReal
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61AlmostEverywhere

abbrev QuartetIndex := Fin 4→ℕ

def quartetFrequencies (m : QuartetIndex) (i : Fin 4) : ℕ := m i+1
def quarticActualCoeff (m : QuartetIndex) : ℝ := (4/Real.pi)^4*(∏ i,sineWeight (m i))
def quartetBox (M : ℕ) : Finset QuartetIndex := Fintype.piFinset (fun _ : Fin 4=>Finset.range M)

def quartetDensityTest (n : ℕ) (m : QuartetIndex) (ψ : ℝ→ℝ) : ℝ :=
    (n:ℝ)*(∫ x in (0:ℝ)..1, ψ x*(∏ i : Fin 4,cosTailError n ((quartetFrequencies m i:ℝ)*x)))
def quartetAtomTest (m : QuartetIndex) (ψ : ℝ→ℝ) : ℝ :=
    ∑ r∈quartetCommonRoots (quartetFrequencies m), ψ r*(∫ y,∏ i : Fin 4,quartetProfile (quartetFrequencies m i) y)
def actualQuarticDensityTest (n : ℕ) (ψ : ℝ→ℝ) : ℝ :=
    (n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|centeredSine n x-rateLimit x|^4)
def actualQuarticPrefixDensityTest (n M : ℕ) (ψ : ℝ→ℝ) : ℝ :=
    (n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|centeredErrorPrefix n M x|^4)
def actualQuarticPrefixAtomTest (M : ℕ) (ψ : ℝ→ℝ) : ℝ :=
    ∑ r∈prefixResonantCenters M (prefixCycleShift M) (prefixCycleShift M+1),
      ψ r*(∫ y,|centeredPrefixProfile M r y|^4)
def actualQuarticAtomTest (ψ : ℝ→ℝ) : ℝ :=
    ∑' r : RationalCyclePoint,actualRationalTestMass 4 ψ r

theorem quartetBox_mem (M : ℕ) (m : QuartetIndex) :
    m∈quartetBox M ↔ ∀ i,m i<M := by simp [quartetBox,Fintype.mem_piFinset]

theorem quartetBox_tendsto : Tendsto quartetBox atTop atTop := by
  apply tendsto_atTop.2
  intro s
  change ∀ᶠ M : ℕ in atTop,∀ m∈s,m∈quartetBox M
  apply (eventually_all_finset s).2
  intro m hm
  simp only [quartetBox_mem]
  have hI : ∀ i : Fin 4, ∀ᶠ M : ℕ in atTop,m i<M := fun i=>eventually_gt_atTop (m i)
  exact eventually_all.2 hI

theorem quarticActualCoeff_nonneg (m : QuartetIndex) : 0≤quarticActualCoeff m := by
  unfold quarticActualCoeff
  exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _=>sineWeight_nonneg _)

theorem quarticActualCoeff_box_sum (M : ℕ) :
    (∑ m∈quartetBox M,quarticActualCoeff m)=(4/Real.pi)^4*(∑ m∈Finset.range M,sineWeight m)^4 := by
  unfold quarticActualCoeff quartetBox
  rw [←Finset.mul_sum,←Finset.sum_pow']

theorem quarticActualCoeff_summable : Summable quarticActualCoeff := by
  apply summable_of_sum_le quarticActualCoeff_nonneg (c:=(4/Real.pi)^4*(1/2)^4)
  intro s
  obtain ⟨M,hM⟩ := ((tendsto_atTop.1 quartetBox_tendsto) s).exists
  refine (Finset.sum_le_sum_of_subset_of_nonneg hM (fun _ _ _=>quarticActualCoeff_nonneg _)).trans ?_
  rw [quarticActualCoeff_box_sum]
  have hs : (∑ m∈Finset.range M,sineWeight m)≤1/2 := by
    rw [←tsum_sineWeight_eq_half]
    exact summable_sineWeight.sum_le_tsum _ (fun _ _=>sineWeight_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _=>sineWeight_nonneg _) hs _

theorem quartet_prod_abs_le_sum_power (u : Fin 4→ℝ) : |∏ i,u i|≤∑ i,|u i|^4 := by
  let A := ∑ i,|u i|^4
  have hA : 0≤A := Finset.sum_nonneg fun _ _=>by positivity
  let J := A^(1/4:ℝ)
  have hJ : 0≤J := Real.rpow_nonneg hA _
  have hpow : J^4=A := by
    unfold J
    rw [←Real.rpow_natCast,←Real.rpow_mul hA]
    norm_num
  have hu (i : Fin 4) : |u i|≤J := by
    apply (pow_le_pow_iff_left₀ (abs_nonneg _) hJ (by norm_num : (4:ℕ)≠0)).1
    rw [hpow]
    exact Finset.single_le_sum (f:=fun i=>|u i|^4) (fun _ _=>by positivity) (Finset.mem_univ _)
  exact (four_product_abs_le u J hu).trans_eq hpow

theorem quartetDensity_integrable (n : ℕ) (hn : 2≤n) (m : QuartetIndex)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (hb : ∀x,|ψ x|≤1) :
    IntervalIntegrable (fun x=>ψ x*(∏ i : Fin 4,cosTailError n ((quartetFrequencies m i:ℝ)*x))) volume 0 1 := by
  have hi (i : Fin 4) : IntervalIntegrable (fun x=>|cosTailError n ((quartetFrequencies m i:ℝ)*x)|^4) volume 0 1 := by
    have h := pairTailPower_intervalIntegrable n (quartetFrequencies m i) hn (by unfold quartetFrequencies; omega) 4 (by norm_num) 0 1
    unfold pairTailPower at h
    simpa only [Real.rpow_ofNat] using h
  have hsum : Integrable (fun x=>∑ i : Fin 4,|cosTailError n ((quartetFrequencies m i:ℝ)*x)|^4) (volume.restrict (Ioc (0:ℝ) 1)) :=
    integrable_finsetSum _ (fun i _=>(hi i).1)
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
  apply hsum.mono'
  · have hf (i : Fin 4) : Measurable (fun x=>cosTailError n ((quartetFrequencies m i:ℝ)*x)) := by
      unfold cosTailError Stein61.cosHarmonic
      fun_prop
    exact (hψ.mul (Finset.measurable_prod _ fun i _=>hf i)).aestronglyMeasurable
  · apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hb x)).trans (quartet_prod_abs_le_sum_power _)

theorem quartetDensity_uniform_bound (n : ℕ) (hn : 2≤n) (m : QuartetIndex)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (hb : ∀x,|ψ x|≤1) :
    |quartetDensityTest n m ψ|≤4*scalarTailMassConst 4 := by
  have hi (i : Fin 4) : IntervalIntegrable (fun x=>|cosTailError n ((quartetFrequencies m i:ℝ)*x)|^4) volume 0 1 := by
    have h := pairTailPower_intervalIntegrable n (quartetFrequencies m i) hn (by unfold quartetFrequencies; omega) 4 (by norm_num) 0 1
    unfold pairTailPower at h
    simpa only [Real.rpow_ofNat] using h
  have hsum : IntervalIntegrable (fun x=>∑ i : Fin 4,|cosTailError n ((quartetFrequencies m i:ℝ)*x)|^4) volume 0 1 := by
    have hh := IntervalIntegrable.sum univ (fun i _=>hi i)
    have he : (∑ i : Fin 4,fun x=>|cosTailError n ((quartetFrequencies m i:ℝ)*x)|^4)=(fun x=>∑ i : Fin 4,|cosTailError n ((quartetFrequencies m i:ℝ)*x)|^4) := by funext x; rw [Finset.sum_apply]
    rwa [he] at hh
  unfold quartetDensityTest
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  have hBound : |∫ x in (0:ℝ)..1,ψ x*(∏ i : Fin 4,cosTailError n ((quartetFrequencies m i:ℝ)*x))|≤
      ∫ x in (0:ℝ)..1,∑ i : Fin 4,|cosTailError n ((quartetFrequencies m i:ℝ)*x)|^4 := by
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    apply intervalIntegral.integral_mono_on zero_le_one (quartetDensity_integrable n hn m ψ hψ hb).abs hsum
    intro x _
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hb x)).trans (quartet_prod_abs_le_sum_power _)
  apply (mul_le_mul_of_nonneg_left hBound (Nat.cast_nonneg _)).trans
  rw [intervalIntegral.integral_finsetSum (fun i _=>hi i),Finset.mul_sum]
  have hEach (i : Fin 4) : (n:ℝ)*(∫ x in (0:ℝ)..1,|cosTailError n ((quartetFrequencies m i:ℝ)*x)|^4)≤ scalarTailMassConst 4 := by
    have he := pairTailPower_integral_unit n (quartetFrequencies m i) hn (by unfold quartetFrequencies;omega) 4 (by norm_num)
    have hM := pairTailMoment_le n hn 4 (by norm_num)
    have hnR : 0<(n:ℝ) := by positivity
    unfold pairTailPower at he
    have he' : (∫ x in (0:ℝ)..1,|cosTailError n ((quartetFrequencies m i:ℝ)*x)|^4)=pairTailMoment n 4 := by simpa only [Real.rpow_ofNat] using he
    rw [he']
    exact (mul_le_mul_of_nonneg_left hM hnR.le).trans_eq (by field_simp)
  exact (Finset.sum_le_sum fun i _=>hEach i).trans_eq (by simp [Finset.card_univ])

theorem quartetPrefix_pointwise (n M : ℕ) (x : ℝ) :
    |centeredErrorPrefix n M x|^4=
      ∑ m∈quartetBox M,quarticActualCoeff m*(∏ i : Fin 4,cosTailError n ((quartetFrequencies m i:ℝ)*x)) := by
  unfold centeredErrorPrefix quarticActualCoeff quartetBox
  rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0≤4/Real.pi),mul_pow]
  have he (z : ℝ) : |z|^4=z^4 := by rw [←abs_pow,abs_of_nonneg (by positivity)]
  rw [he,Finset.sum_pow',Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.prod_mul_distrib]
  simp only [quartetFrequencies,Nat.cast_add,Nat.cast_one]
  rw [mul_assoc]

theorem quartetPrefix_density_eq (n M : ℕ) (hn : 2≤n) (ψ : ℝ→ℝ)
    (hψ : Measurable ψ) (hb : ∀ x,|ψ x|≤1) :
    actualQuarticPrefixDensityTest n M ψ=∑ m∈quartetBox M,quarticActualCoeff m*quartetDensityTest n m ψ := by
  unfold actualQuarticPrefixDensityTest quartetDensityTest
  simp_rw [quartetPrefix_pointwise,Finset.mul_sum]
  have he (m : QuartetIndex) (x : ℝ) :
      ψ x*(quarticActualCoeff m*(∏ i : Fin 4,cosTailError n ((quartetFrequencies m i:ℝ)*x)))=
      quarticActualCoeff m*(ψ x*(∏ i : Fin 4,cosTailError n ((quartetFrequencies m i:ℝ)*x))) := by ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun m _=>(quartetDensity_integrable n hn m ψ hψ hb).const_mul _),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [intervalIntegral.integral_const_mul]
  ring

theorem quartetFull_density_eq (n : ℕ) (hn : 2≤n) (ψ : ℝ→ℝ) (hψ : Measurable ψ) (hb : ∀ x,|ψ x|≤1) :
    Summable (fun m : QuartetIndex=>quarticActualCoeff m*quartetDensityTest n m ψ) ∧
    actualQuarticDensityTest n ψ=∑' m : QuartetIndex,quarticActualCoeff m*quartetDensityTest n m ψ := by
  have hs : Summable (fun m : QuartetIndex=>quarticActualCoeff m*quartetDensityTest n m ψ) := by
    apply (quarticActualCoeff_summable.mul_right (4*scalarTailMassConst 4)).of_norm_bounded
    intro m
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (quarticActualCoeff_nonneg _)]
    exact mul_le_mul_of_nonneg_left (quartetDensity_uniform_bound n hn m ψ hψ hb) (quarticActualCoeff_nonneg _)
  refine ⟨hs,?_⟩
  have hsum := hs.hasSum.comp quartetBox_tendsto
  change Tendsto (fun M=>∑ m∈quartetBox M,quarticActualCoeff m*quartetDensityTest n m ψ) atTop
    (𝓝 (∑' m,quarticActualCoeff m*quartetDensityTest n m ψ)) at hsum
  simp_rw [←quartetPrefix_density_eq n _ hn ψ hψ hb] at hsum
  have hDensity : Tendsto (fun M=>actualQuarticPrefixDensityTest n M ψ) atTop (𝓝 (actualQuarticDensityTest n ψ)) := by
    -- uniform estimate gives the limit as M→∞
    rw [←tendsto_sub_nhds_zero_iff]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let B := (1:ℝ)*4*actualLpUniformConst 4*(3*actualLpUniformConst 4)^((4:ℝ)-1)
    apply squeeze_zero' (g:=fun M : ℕ=>B/(2*(M:ℝ)+1)) (Eventually.of_forall fun _=>norm_nonneg _)
    · apply Eventually.of_forall
      intro M
      have h := actual_density_prefix_uniform_n n M hn 4 (by norm_num) ψ hψ 1 (by norm_num) hb
      unfold actualQuarticPrefixDensityTest actualQuarticDensityTest
      rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
      change ‖(n:ℝ)*(∫ x,ψ x*|centeredErrorPrefix n M x|^4 ∂unitLebesgue)-
        (n:ℝ)*(∫ x,ψ x*|centeredSine n x-rateLimit x|^4 ∂unitLebesgue)‖≤_
      rw [Real.norm_eq_abs,abs_sub_comm]
      simpa only [Real.rpow_ofNat] using h
    · have hm : Tendsto (fun M : ℕ=>2*(M:ℝ)+1) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1 ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num))
      exact tendsto_const_nhds.div_atTop hm
  exact tendsto_nhds_unique hDensity hsum

#print axioms quarticActualCoeff_summable
#print axioms quartetPrefix_density_eq
#print axioms quartetFull_density_eq
end SineSquareTail
