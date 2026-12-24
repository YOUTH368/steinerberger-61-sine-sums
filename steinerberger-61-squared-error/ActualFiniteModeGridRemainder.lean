/- SPDX-License-Identifier: MIT -/
import ActualFiniteModeGridGeometry
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter Finset
open scoped Topology BigOperators Interval ENNReal
namespace SineResonance
open SineSquareTail Stein61Rate Stein61 Stein61Fourier SingleModeSuperquadratic

theorem finiteModeTail_remainder_bound (S : Finset ℕ) (b : ℕ→ℝ) (Q n : ℕ) (hQ : 0<Q) (hn : 0<n)
    (hm : ∀ m∈S,0<m) (hdiv : ∀ m∈S,m∣Q)
    (δ x : ℝ) (hδ : 0<δ) (hδ2 : δ≤1/2) (hsmall : ∀ m∈S,(m:ℝ)*δ≤1/(2*(Q:ℝ)))
    (hx : x∈gridRemainder Q δ) :
    |finiteModeTail S b n x|≤finiteModeCoeffMass S b/(δ*(n:ℝ)) := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  unfold finiteModeTail
  calc
    _ ≤ ∑ m∈S,|b m*cosTailError n ((m:ℝ)*x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m∈S,|b m| *(1/(δ*(n:ℝ))) := by
      apply Finset.sum_le_sum
      intro m hm'
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have hg := remainder_gap_lower Q m hQ (hm m hm') (hdiv m hm') δ x hδ (hsmall m hm') hδ2 hx
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg hn'.le) (abs_nonneg (cosTailError n ((m:ℝ)*x)))
      have h := hh.trans (cosTailError_times_gap_le n hn ((m:ℝ)*x))
      apply (le_div_iff₀ (show 0<δ*(n:ℝ) by positivity)).2
      nlinarith
    _ = _ := by rw [←Finset.sum_mul]; unfold finiteModeCoeffMass; ring

theorem gridPeriod_measure (δ : ℝ) : volume (gridPeriod δ)=1 := by
  unfold gridPeriod
  rw [Real.volume_Icc,show 1-δ-(-δ)=(1:ℝ) by ring,ENNReal.ofReal_one]

theorem gridRemainder_measure_le (Q : ℕ) (δ : ℝ) : volume (gridRemainder Q δ)≤1 := by
  have h := measure_mono (μ:=volume) (sdiff_subset : gridRemainder Q δ⊆gridPeriod δ)
  rwa [gridPeriod_measure] at h

/-- Uniform scaled remainder estimate, no dependence on the admissible test
other than its sup bound. This is the missing global exterior error. -/
theorem actualGrid_remainder_estimate (S : Finset ℕ) (b : ℕ→ℝ) (Q n : ℕ) (hQ : 0<Q) (hn : 0<n)
    (hm : ∀ m∈S,0<m) (hdiv : ∀ m∈S,m∣Q)
    (p δ : ℝ) (hp : 2<p) (hδ : 0<δ) (hδ2 : δ≤1/2)
    (hsmall : ∀ m∈S,(m:ℝ)*δ≤1/(2*(Q:ℝ))) (ψ : ℝ→ℝ) (hb : ∀ x,|ψ x|≤1) :
    |(n:ℝ)^2*(∫ x in gridRemainder Q δ,ψ x* |finiteModeTail S b n x|^p)|≤
      (finiteModeCoeffMass S b/δ)^p*(n:ℝ)^(2-p) := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  let A := finiteModeCoeffMass S b/δ
  have hA : 0≤A := div_nonneg (finiteModeCoeffMass_nonneg S b) hδ.le
  have hR := gridRemainder_measure_le Q δ
  have hRfin : volume (gridRemainder Q δ)<⊤ := hR.trans_lt ENNReal.one_lt_top
  have hV : volume.real (gridRemainder Q δ)≤1 := by
    have hh := ENNReal.toReal_mono ENNReal.one_ne_top hR
    simpa [Measure.real] using hh
  have hNorm : ‖∫ x in gridRemainder Q δ,ψ x* |finiteModeTail S b n x|^p‖≤(A/(n:ℝ))^p*volume.real (gridRemainder Q δ) := by
    apply norm_setIntegral_le_of_norm_le_const hRfin
    intro x hx
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    apply (mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _) (hb x)).trans
    apply Real.rpow_le_rpow (abs_nonneg _) _ (by linarith)
    have hh := finiteModeTail_remainder_bound S b Q n hQ hn hm hdiv δ x hδ hδ2 hsmall hx
    unfold A
    exact hh.trans_eq (by ring)
  have hNorm' : ‖∫ x in gridRemainder Q δ,ψ x* |finiteModeTail S b n x|^p‖≤(A/(n:ℝ))^p :=
    hNorm.trans (mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _) hV)
  rw [abs_mul,abs_of_nonneg (by positivity)]
  calc
    _ ≤ (n:ℝ)^2*(A/(n:ℝ))^p := mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hNorm') (by positivity)
    _ = A^p*(n:ℝ)^(2-p) := by rw [Real.div_rpow hA hn'.le,Real.rpow_sub hn',Real.rpow_two]; ring

theorem gridRemainder_error_tendsto (S : Finset ℕ) (b : ℕ→ℝ) (Q j : ℕ) (hQ : 0<Q) (p δ : ℝ)
    (hp : 2<p) :
    Tendsto (fun k=> (finiteModeCoeffMass S b/δ)^p*((Q*k+j:ℕ):ℝ)^(2-p)) atTop (𝓝 0) := by
  have hN := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (progression_tendsto Q j hQ)
  have hh := (tendsto_rpow_neg_atTop (show 0<p-2 by linarith)).comp hN
  have he : -(p-2)=2-p := by ring
  rw [he] at hh
  simpa only [Function.comp_apply,mul_zero] using hh.const_mul ((finiteModeCoeffMass S b/δ)^p)

theorem finiteModeTail_test_periodic (S : Finset ℕ) (b : ℕ→ℝ) (n : ℕ) (p : ℝ) (ψ : ℝ→ℝ)
    (hper : Function.Periodic ψ 1) :
    Function.Periodic (fun x=>ψ x* |finiteModeTail S b n x|^p) 1 := by
  intro x
  change ψ (x+1)* |finiteModeTail S b n (x+1)|^p=_
  rw [hper x,finiteModeTail_periodic S b n x]

/-- Exact cell-plus-complement integral decomposition on a shifted period.
Endpoints are harmless because closed intervals differ by a null set. -/
theorem actualGrid_integral_decomposition (S : Finset ℕ) (b : ℕ→ℝ) (Q n : ℕ) (hQ : 0<Q) (hn : 2≤n)
    (hm : ∀ m∈S,0<m) (p δ : ℝ) (hp : 2<p) (hδ : 0<δ) (hδQ : 2*δ<1/(Q:ℝ))
    (ψ : ℝ→ℝ) (hc : Continuous ψ) (hper : Function.Periodic ψ 1) :
    (∫ x in (0:ℝ)..1,ψ x* |finiteModeTail S b n x|^p)=
      (∑ r∈rationalGrid Q,∫ x in r-δ..r+δ,ψ x* |finiteModeTail S b n x|^p)+
      ∫ x in gridRemainder Q δ,ψ x* |finiteModeTail S b n x|^p := by
  let f : ℝ→ℝ := fun x=>ψ x* |finiteModeTail S b n x|^p
  have hI : IntegrableOn f (gridPeriod δ) := by
    unfold gridPeriod
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -δ≤1-δ)).1
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -δ≤1-δ)).2
      (finiteModeTail_power_integrableOn S b n hn hm p _ _ (by linarith) (by linarith))).continuousOn_mul hc.continuousOn
  have hPer : (∫ x in gridPeriod δ,f x) = ∫ x in (0:ℝ)..1,f x := by
    unfold gridPeriod
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith : -δ≤1-δ)]
    have hh := (finiteModeTail_test_periodic S b n p ψ hper).intervalIntegral_add_eq (-δ) 0
    simpa [f,sub_eq_add_neg,add_comm] using hh
  have hSub := gridCellUnion_subset_period Q hQ δ hδ.le hδQ.le
  have hRem : (∫ x in gridRemainder Q δ,f x)=(∫ x in gridPeriod δ,f x)-(∫ x in gridCellUnion Q δ,f x) :=
    setIntegral_sdiff (gridCellUnion_measurable Q δ) hI hSub
  have hUnion : (∫ x in gridCellUnion Q δ,f x)=∑ r∈rationalGrid Q,∫ x in gridCell δ r,f x := by
    unfold gridCellUnion
    exact integral_biUnion_finset _ (fun _ _=>measurableSet_Icc) (gridCells_disjoint Q hQ δ hδQ)
      (fun r hr=>hI.mono_set (gridCell_subset_period Q hQ δ hδ.le hδQ.le r hr))
  have hCell (r : ℝ) : (∫ x in gridCell δ r,f x)=∫ x in r-δ..r+δ,f x := by
    unfold gridCell
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith : r-δ≤r+δ)]
  change (∫ x in (0:ℝ)..1,f x)=_
  rw [←hPer,hRem,hUnion]
  simp_rw [hCell]
  change _=(∑ r∈rationalGrid Q,∫ x in r-δ..r+δ,f x)+_
  ring

#print axioms actualGrid_remainder_estimate
#print axioms actualGrid_integral_decomposition
end SineResonance
