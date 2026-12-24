/- SPDX-License-Identifier: MIT -/
import ActualFiniteModeMassMoment
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter Finset
open scoped Topology BigOperators Interval
namespace SineResonance
open SineSquareTail Stein61Rate Stein61 Stein61Fourier SingleModeSuperquadratic

def finiteModeTail (S : Finset ℕ) (b : ℕ→ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ m∈S,b m*cosTailError n ((m:ℝ)*x)
def rationalCenter (Q h : ℕ) : ℝ := (h:ℝ)/(Q:ℝ)

theorem finiteModeScalar_eq_tail (S : Finset ℕ) (b : ℕ→ℝ) (Q h j k : ℕ) (y : ℝ) :
    finiteModeScalar S b Q h j k y=finiteModeTail S b (Q*k+j) (rationalCenter Q h+y/((Q*k+j:ℕ):ℝ)) := rfl

/-- Exact microscopic-to-physical change of variables for any real
integrand. This identity uses only the existing actual kernel. -/
theorem microWindow_integral_scale (n : ℕ) (hn : 0<n) (δ r : ℝ) (hδ : 0≤δ) (f : ℝ→ℝ) :
    (∫ y,(generalMicroWindow n δ).indicator (fun y=>f (r+y/(n:ℝ))) y)=
      (n:ℝ)*(∫ x in r-δ..r+δ, f x) := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  rw [integral_indicator (show MeasurableSet (generalMicroWindow n δ) from measurableSet_Icc)]
  unfold generalMicroWindow
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith [mul_nonneg hnR.le hδ] : -((n:ℝ)*δ)≤(n:ℝ)*δ)]
  simp_rw [div_eq_mul_inv,mul_comm (_:ℝ) ((n:ℝ)⁻¹)]
  rw [intervalIntegral.integral_comp_add_mul f (inv_ne_zero hnR.ne') r]
  simp only [inv_inv,smul_eq_mul]
  have h1 : r+(n:ℝ)⁻¹*(-((n:ℝ)*δ))=r-δ := by field_simp; ring
  have h2 : r+(n:ℝ)⁻¹*((n:ℝ)*δ)=r+δ := by field_simp
  rw [h1,h2]

theorem finiteModeMicroMass_eq_physical (S : Finset ℕ) (b : ℕ→ℝ) (Q h j k : ℕ) (hk : 0<Q*k+j)
    (p δ : ℝ) (hδ : 0≤δ) :
    (∫ y,generalCutActual (fun k=>Q*k+j) (finiteModeScalar S b Q h j) p δ k y)=
      ((Q*k+j:ℕ):ℝ)*(∫ x in rationalCenter Q h-δ..rationalCenter Q h+δ,
        |finiteModeTail S b (Q*k+j) x|^p) := by
  unfold generalCutActual
  simp_rw [finiteModeScalar_eq_tail]
  exact microWindow_integral_scale (Q*k+j) hk δ (rationalCenter Q h) hδ (fun x=>|finiteModeTail S b (Q*k+j) x|^p)

def physicalMomentIntegrand (S : Finset ℕ) (b : ℕ→ℝ) (n : ℕ) (p r : ℝ) (ε : Option ℝ) (x : ℝ) : ℝ :=
  match ε with
  | none=>|x-r| * |finiteModeTail S b n x|^p
  | some e=>if |x-r|≥e then |x-r| * |finiteModeTail S b n x|^p else 0

theorem finiteModeMicroMoment_eq_physical (S : Finset ℕ) (b : ℕ→ℝ) (Q h j k : ℕ) (hk : 0<Q*k+j)
    (p δ : ℝ) (hδ : 0≤δ) (ε : Option ℝ) :
    (∫ y,generalMomentFiltered (fun k=>Q*k+j) (finiteModeScalar S b Q h j) p δ ε k y)=
      ((Q*k+j:ℕ):ℝ)^2*(∫ x in rationalCenter Q h-δ..rationalCenter Q h+δ,
        physicalMomentIntegrand S b (Q*k+j) p (rationalCenter Q h) ε x) := by
  let n := Q*k+j
  let r := rationalCenter Q h
  have hnR : 0<(n:ℝ) := by exact_mod_cast hk
  let f := physicalMomentIntegrand S b n p r ε
  have he (y : ℝ) : generalMomentFiltered (fun k=>Q*k+j) (finiteModeScalar S b Q h j) p δ ε k y=
      (n:ℝ)*(generalMicroWindow n δ).indicator (fun y=>f (r+y/(n:ℝ))) y := by
    have hAbs : |r+y/(n:ℝ)-r|=|y|/(n:ℝ) := by rw [add_sub_cancel_left,abs_div,abs_of_pos hnR]
    have hEq : (n:ℝ)* (|r+y/(n:ℝ)-r| * |finiteModeTail S b n (r+y/(n:ℝ))|^p)=
      |y| * |finiteModeTail S b n (r+y/(n:ℝ))|^p := by rw [hAbs]; field_simp
    cases ε with
    | none =>
      unfold generalMomentFiltered generalMomentIntegrand f physicalMomentIntegrand
      dsimp only
      change (generalMicroWindow n δ).indicator (fun y=>|y| * |finiteModeScalar S b Q h j k y|^p) y=_
      by_cases hw : y∈generalMicroWindow n δ
      · rw [indicator_of_mem hw,indicator_of_mem hw,finiteModeScalar_eq_tail]
        exact hEq.symm
      · rw [indicator_of_notMem hw,indicator_of_notMem hw,mul_zero]
    | some e =>
      unfold generalMomentFiltered generalMomentIntegrand f physicalMomentIntegrand
      dsimp only
      change (if |y|≥(n:ℝ)*e then (generalMicroWindow n δ).indicator (fun y=>|y| * |finiteModeScalar S b Q h j k y|^p) y else 0)=_
      by_cases hw : y∈generalMicroWindow n δ
      · rw [indicator_of_mem hw,indicator_of_mem hw]
        have ht : (n:ℝ)*e≤|y| ↔ e≤|r+y/(n:ℝ)-r| := by rw [hAbs,le_div_iff₀ hnR,mul_comm]
        by_cases hye : (n:ℝ)*e≤|y|
        · rw [if_pos hye,if_pos (ht.mp hye),finiteModeScalar_eq_tail]
          exact hEq.symm
        · rw [if_neg hye,if_neg (fun h=>hye (ht.mpr h)),mul_zero]
      · rw [indicator_of_notMem hw,indicator_of_notMem hw,mul_zero]
        split_ifs <;> rfl
  simp_rw [he,integral_const_mul,microWindow_integral_scale n hk δ r hδ f]
  change (n:ℝ)*((n:ℝ)*(∫ x in r-δ..r+δ,f x))= (n:ℝ)^2*(∫ x in r-δ..r+δ,f x)
  ring

theorem actual_finite_physicalMass_first_correction (S : Finset ℕ) (b : ℕ→ℝ) (Q h j : ℕ)
    (hQ : 0<Q) (hm : ∀ m∈S,0<m) (p δ : ℝ) (hp : 2<p) (hδ : 0<δ) (hδ2 : δ≤1/2)
    (hsmall : ∀ m∈S,(m:ℝ)*δ≤1/(2*(Q:ℝ))) :
    Tendsto (fun k=>((Q*k+j:ℕ):ℝ)*
      (((Q*k+j:ℕ):ℝ)*(∫ x in rationalCenter Q h-δ..rationalCenter Q h+δ, |finiteModeTail S b (Q*k+j) x|^p)-
        (∫ y,|finiteModeProfile S b Q h y|^p))) atTop
      (𝓝 (∫ y,(p* |finiteModeProfile S b Q h y|^(p-2)*finiteModeProfile S b Q h y)*
        finiteModeCorrection S b Q h j y)) := by
  apply (actual_finite_localMass_first_correction S b Q h j hQ hm p δ hp hδ hδ2 hsmall).congr'
  filter_upwards [tendsto_atTop.1 (progression_tendsto Q j hQ) 1] with k hk
  rw [finiteModeMicroMass_eq_physical S b Q h j k (by omega) p δ hδ.le]

theorem actual_finite_physicalMoment_tendsto (S : Finset ℕ) (b : ℕ→ℝ) (Q h j : ℕ)
    (hQ : 0<Q) (hm : ∀ m∈S,0<m) (p δ : ℝ) (hp : 2<p) (hδ : 0<δ) (hδ2 : δ≤1/2)
    (hsmall : ∀ m∈S,(m:ℝ)*δ≤1/(2*(Q:ℝ))) (ε : Option ℝ) (hε : ∀ e,ε=some e→0<e) :
    Tendsto (fun k=>((Q*k+j:ℕ):ℝ)^2*(∫ x in rationalCenter Q h-δ..rationalCenter Q h+δ,
        physicalMomentIntegrand S b (Q*k+j) p (rationalCenter Q h) ε x)) atTop
      (𝓝 (match ε with | none=>∫ y,|y| * |finiteModeProfile S b Q h y|^p | some _=>0)) := by
  apply (actual_finite_localMoment_tendsto S b Q h j hQ hm p δ hp hδ hδ2 hsmall ε hε).congr'
  filter_upwards [tendsto_atTop.1 (progression_tendsto Q j hQ) 1] with k hk
  exact finiteModeMicroMoment_eq_physical S b Q h j k (by omega) p δ hδ.le ε

#print axioms actual_finite_physicalMass_first_correction
#print axioms actual_finite_physicalMoment_tendsto
end SineResonance
