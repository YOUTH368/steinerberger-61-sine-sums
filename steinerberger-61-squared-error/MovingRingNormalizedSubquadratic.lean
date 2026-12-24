/- SPDX-License-Identifier: MIT -/
import MovingRingSubquadraticRawWithScale
import MovingRingNormalizedRateTransfer
import SharpTentScaleChoice
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace SineMovingRing
open SineSquareTail Stein61 Stein61Rate Stein61Fourier SineSharpLower

theorem actualSubquadratic_mass_error (p : ℝ) (hp : 1<p) (hp2 : p<2) (n : ℕ) (hn : 2≤n) :
    |actualFiniteMass n p-actualAtomMass p| ≤ sharpSubquadraticRateConst p*(n:ℝ)^(1-p) := by
  have h := actualSubquadratic_raw_upper p hp hp2 n hn (fun _=>1) measurable_const
    (by intro; rfl) 1 0 (by norm_num) (by norm_num) (by intro; norm_num) (by intro; norm_num)
  simpa only [actualFiniteMass,actualAtomMass,add_zero,mul_one] using h

/-- Closed genuine probability normalized upper for 1<p<2, transferred from
the sharp actual raw weak-test rate and actual total-mass control. -/
theorem normalizedSubquadratic_upper (p : ℝ) (hp : 1<p) (hp2 : p<2) :
    ∃ B : ℝ, 0<B ∧ ∃ N : ℕ, ∀ n≥N, ∀ ψ : ℝ→ℝ, Measurable ψ →
      Function.Periodic ψ 1 → ∀ G L : ℝ, 0≤G → 0≤L →
      (∀ x,|ψ x|≤G) → (∀ x y,|ψ x-ψ y|≤L*|x-y|) →
      |(∫ x,ψ x ∂finitePowerProbability n p)-(∫ x,ψ x ∂atomPowerProbability p)|
        ≤B*(G+L)*(n:ℝ)^(1-p) := by
  let E (n : ℕ) := (n:ℝ)^(1-p)
  have ht : Tendsto E atTop (𝓝 0) := by
    change Tendsto ((fun x : ℝ=>x^(1-p)) ∘ (Nat.cast : ℕ→ℝ)) atTop (𝓝 0)
    rw [←show -(p-1)=1-p by ring]
    exact (tendsto_rpow_neg_atTop (by linarith : 0<p-1)).comp tendsto_natCast_atTop_atTop
  have hC := sharpSubquadraticRateConst_nonneg p hp
  apply normalizedPowerMeasure_upper_of_rate p hp (sharpSubquadraticRateConst p+1) (by linarith)
    E (fun n=>Real.rpow_nonneg (Nat.cast_nonneg _) _) ht
  intro n hn ψ hψ hper G L hG hL hb hLip
  have h := actualSubquadratic_raw_upper p hp hp2 n hn ψ hψ hper G L hG hL hb hLip
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)) (by positivity))

/-- Fixed ring scale is selected after absorbing the normalization mass error.
The α^(2−p) gain strictly dominates the linear-in-α penalty for 1<p<2. -/
theorem normalizedSubquadratic_lower (p : ℝ) (hp : 1<p) (hp2 : p<2) :
    IsProbabilityMeasure (atomPowerProbability p) ∧
    ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ n≥N, IsProbabilityMeasure (finitePowerProbability n p) ∧
      ∃ ψ : ℝ→ℝ, (∀ x,|ψ x|≤(1/4:ℝ)) ∧
      (∀ x y,|ψ x-ψ y|≤(1/2:ℝ)*|x-y|) ∧ Function.Periodic ψ 1 ∧
      c*(n:ℝ)^(1-p)≤ (∫ x,ψ x ∂finitePowerProbability n p)-(∫ x,ψ x ∂atomPowerProbability p) := by
  refine ⟨atomPowerProbability_isProbability p hp,?_⟩
  let C := sharpSubquadraticRateConst p
  have hC : 0≤C := sharpSubquadraticRateConst_nonneg p hp
  let D := sharpTentErrorConst p+C/2
  have hD : 0≤D := by unfold D; linarith [sharpTentErrorConst_nonneg p hp]
  obtain ⟨α,hα,hα1,hgain⟩ := SharpGrouping.tentScale_exists p (tentRingLowerConstant p) D
    hp hp2 (tentRingLowerConstant_pos p) hD
  let δ := tentRingLowerConstant p*α^(2-p)-D*α
  have hδ : 0<δ := hgain
  obtain ⟨U,hU,hUniform⟩ := actualFiniteMass_uniform p hp
  obtain ⟨N,hN⟩ := exists_nat_ge (max 2 (40/α))
  refine ⟨δ/(2*U),by positivity,N,?_⟩
  intro n hn
  have hnR : (N:ℝ)≤n := by exact_mod_cast hn
  have hn2 : 2≤n := by
    exact_mod_cast (show (2:ℝ)≤n from (le_max_left _ _).trans (hN.trans hnR))
  have hnlarge : 40/α≤(n:ℝ) := (le_max_right _ _).trans (hN.trans hnR)
  refine ⟨finitePowerProbability_isProbability n hn2 p hp,?_⟩
  let E := (n:ℝ)^(1-p)
  have hE : 0≤E := by positivity
  let θ := movingRing α
  let ψ (x : ℝ) := θ x/2
  obtain ⟨hB,hL,hPer⟩ := movingRing_half_test_bounds α hα.le hα1
  refine ⟨ψ,hB,hL,hPer,?_⟩
  let m := actualFiniteMass n p
  let M := actualAtomMass p
  let F := actualFiniteTest n p θ
  let A := actualAtomTest p θ
  have hm : 0 < m := actualFiniteMass_pos p hp n hn2
  have hM : 0<M := (actualAtomMass_pos_finite p hp).2
  have hRaw : (tentRingLowerConstant p*α^(2-p)-sharpTentErrorConst p*α)*E≤F-A :=
    actualSubquadratic_fixed_scale_raw_lower p hp hp2 α hα hα1 n hn2 hnlarge
  have hmass : |m-M|≤C*E := actualSubquadratic_mass_error p hp hp2 n hn2
  have hA : |A/M|≤α/2 := normalizedAtomTest_abs_bound p hp θ (α/2) (by
    intro x
    rw [abs_of_nonneg (movingRing_nonneg _ _)]
    exact movingRing_le α x hα.le)
  have hmix : -(α/2*(C*E))≤(A/M)*(M-m) := by
    have h := mul_le_mul hA (show |M-m|≤C*E by rw [abs_sub_comm]; exact hmass)
      (abs_nonneg _) (by positivity : 0≤α/2)
    rw [←abs_mul] at h
    linarith [neg_le_abs ((A/M)*(M-m))]
  have hsum : δ*E≤(F-A)+(A/M)*(M-m) := by
    calc
      _=(tentRingLowerConstant p*α^(2-p)-sharpTentErrorConst p*α)*E-(α/2*(C*E)) := by unfold δ D; ring
      _≤_ := by linarith only [hRaw,hmix]
  have hnorm : δ*E/U≤F/m-A/M := by
    have he : F/m-A/M=((F-A)+(A/M)*(M-m))/m := by
      field_simp [hm.ne',hM.ne']
      ring
    rw [he]
    exact (div_le_div_of_nonneg_left (by positivity) hm (hUniform n hn2)).trans
      (div_le_div_of_nonneg_right hsum hm.le)
  have hI : actualFiniteTest n p ψ=(1/2:ℝ)*F := by
    unfold F actualFiniteTest
    have he : (fun x=>ψ x*|centeredSine n x-rateLimit x|^p)=
        (fun x=>(1/2:ℝ)*(θ x*|centeredSine n x-rateLimit x|^p)) := by
      funext x
      unfold ψ
      ring
    rw [he,integral_const_mul]
    ring
  have hT : actualAtomTest p ψ=(1/2:ℝ)*A := by
    unfold A actualAtomTest
    rw [←tsum_mul_left]
    apply tsum_congr
    intro r
    unfold actualRationalTestMass ψ
    ring
  rw [finitePowerProbability_integral n hn2 p hp ψ,atomPowerProbability_integral p hp ψ]
  unfold normalizedFiniteTest normalizedAtomTest
  rw [hI,hT]
  change δ/(2*U)*E≤(1/2:ℝ)*F/m-(1/2:ℝ)*A/M
  calc
    _=(1/2:ℝ)*(δ*E/U) := by ring
    _≤(1/2:ℝ)*(F/m-A/M) := mul_le_mul_of_nonneg_left hnorm (by norm_num)
    _=_ := by ring

#print axioms actualSubquadratic_mass_error
#print axioms normalizedSubquadratic_upper
#print axioms normalizedSubquadratic_lower
end SineMovingRing
