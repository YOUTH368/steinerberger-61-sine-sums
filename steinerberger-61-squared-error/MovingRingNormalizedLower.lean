/- SPDX-License-Identifier: MIT -/
import MovingRingActualLower
import ActualPDensityTransfer
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Stein61 Stein61Rate Stein61Fourier Stein61AlmostEverywhere
open scoped ENNReal
namespace SineMovingRing
open SineSquareTail SineGeneralP

def actualFiniteTest (n : ℕ) (p : ℝ) (ψ : ℝ→ℝ) : ℝ :=
  (n:ℝ)*(∫ x,ψ x*|centeredSine n x-rateLimit x|^p ∂unitLebesgue)

def actualAtomTest (p : ℝ) (ψ : ℝ→ℝ) : ℝ :=
  ∑' r : SineSquareTail.RationalCyclePoint,actualRationalTestMass p ψ r

def actualFiniteMass (n : ℕ) (p : ℝ) : ℝ := actualFiniteTest n p (fun _=>1)
def actualAtomMass (p : ℝ) : ℝ := actualAtomTest p (fun _=>1)

theorem actualFiniteTest_interval (n : ℕ) (p : ℝ) (ψ : ℝ→ℝ) :
    actualFiniteTest n p ψ=(n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|centeredSine n x-rateLimit x|^p) := by
  unfold actualFiniteTest unitLebesgue
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]

theorem actualFiniteMass_uniform (p : ℝ) (hp : 1<p) :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 2≤n → actualFiniteMass n p≤C := by
  let C := p*actualLpUniformConst p*(3*actualLpUniformConst p)^(p-1)
  refine ⟨|C|+1,by positivity,?_⟩
  intro n hn
  have h := actual_density_prefix_uniform_n n 0 hn p hp (fun _=>1) measurable_const 1 (by norm_num) (by intro;norm_num)
  have hp0 : p≠0 := by linarith
  simp only [centeredErrorPrefix,Finset.range_zero,Finset.sum_empty,mul_zero,abs_zero,
    Real.zero_rpow hp0,integral_zero,sub_zero,Nat.cast_zero,zero_add,
    one_mul,div_one] at h
  have hh : |actualFiniteMass n p|≤C := by simpa only [actualFiniteMass,actualFiniteTest,C,one_mul] using h
  linarith [le_abs_self (actualFiniteMass n p),le_abs_self C]

theorem actualFiniteMass_pos (p : ℝ) (hp : 1<p) (n : ℕ) (hn : 2≤n) : 0<actualFiniteMass n p := by
  obtain ⟨b,hb,hb1,h⟩ := movingRing_density_lower p hp
  let a := b/(n:ℝ)
  have ha : 0<a := by positivity
  have he := h n hn
  rw [←actualFiniteTest_interval n p] at he
  have hF := movingRing_actualPower_integrable n hn p hp a ha.le
  have hP := actualErrorPower_integrable n hn p hp
  have hI := integral_mono hF (hP.const_mul (a/2)) (fun x=>
    mul_le_mul_of_nonneg_right (movingRing_le a x ha.le) (by positivity))
  rw [integral_const_mul] at hI
  have hm := mul_le_mul_of_nonneg_left hI (show 0≤(n:ℝ) by positivity)
  have hM : actualFiniteTest n p (movingRing a)≤(a/2)*actualFiniteMass n p := by
    unfold actualFiniteMass actualFiniteTest
    simp only [one_mul]
    exact hm.trans_eq (by ring)
  have htest : 0<actualFiniteTest n p (movingRing a) := lt_of_lt_of_le (by positivity) he
  by_contra! h0
  exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤a/2) h0)) (htest.trans_le hM)

theorem actualAtomMass_pos_finite (p : ℝ) (hp : 1<p) :
    Summable (fun r : SineSquareTail.RationalCyclePoint=>actualDenominatorMass p (r.1.den:ℝ)) ∧
    0<actualAtomMass p := by
  let D := ((2*Real.pi/9)*‖(cosTailErrorProfile_memLp p hp).toLp cosTailErrorProfile‖)^p
  have hD : 0≤D := by
    unfold D
    exact Real.rpow_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg) _
  have h0 (r : SineSquareTail.RationalCyclePoint) :
      0≤actualDenominatorMass p (r.1.den:ℝ) := by
    unfold actualDenominatorMass
    exact powerMass_nonneg _ _
  have hterm (r : SineSquareTail.RationalCyclePoint) :
      actualDenominatorMass p (r.1.den:ℝ)≤D*(r.1.den:ℝ)^(-(2*p+1)) := by
    have hq : 0<(r.1.den:ℝ) := by exact_mod_cast Rat.den_pos r.1
    have hq1 : 1≤(r.1.den:ℝ) := by exact_mod_cast Rat.den_pos r.1
    have h := kernel_denominator_mass_upper hp.le hq1 _ (cosTailErrorProfile_memLp p hp)
    change actualDenominatorMass p (r.1.den:ℝ)≤D/(r.1.den:ℝ)^(2*p+1) at h
    simpa only [div_eq_mul_inv,Real.rpow_neg hq.le] using h
  have hs := ((SineSquareTail.rationalCycle_den_rpow_summable (2*p+1) (by linarith)).mul_left D).of_nonneg_of_le h0 hterm
  refine ⟨hs,?_⟩
  let r : SineSquareTail.RationalCyclePoint := ⟨1,by norm_num⟩
  have hpos : 0<actualDenominatorMass p (r.1.den:ℝ) :=
    actual_denominator_mass_pos hp (by exact_mod_cast Rat.den_pos r.1)
  unfold actualAtomMass actualAtomTest actualRationalTestMass
  simp only [one_mul]
  exact hpos.trans_le (hs.le_tsum r (fun s _=>h0 s))

def normalizedFiniteTest (n : ℕ) (p : ℝ) (ψ : ℝ→ℝ) : ℝ :=
  actualFiniteTest n p ψ / actualFiniteMass n p
def normalizedAtomTest (p : ℝ) (ψ : ℝ→ℝ) : ℝ :=
  actualAtomTest p ψ / actualAtomMass p

theorem normalizedTests_one (p : ℝ) (hp : 1<p) (n : ℕ) (hn : 2≤n) :
    normalizedFiniteTest n p (fun _=>1)=1 ∧ normalizedAtomTest p (fun _=>1)=1 := by
  unfold normalizedFiniteTest normalizedAtomTest
  exact ⟨div_self (actualFiniteMass_pos p hp n hn).ne',
    div_self (actualAtomMass_pos_finite p hp).2.ne'⟩

/-- Normalized actual centered-density and rational-atom expectation tests
have a positive Ω(1/n) moving-ring discrepancy. Denominators are positive
and the constant-one tests are separately proved equal to one. -/
theorem normalizedMovingRing_lower (p : ℝ) (hp : 1<p) :
    ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ n≥N, ∃ ψ : ℝ→ℝ,
      (∀ x,|ψ x|≤(1/4:ℝ)) ∧
      (∀ x y,|ψ x-ψ y|≤(1/2:ℝ)*|x-y|) ∧ Function.Periodic ψ 1 ∧
      c/(n:ℝ)≤normalizedFiniteTest n p ψ-normalizedAtomTest p ψ := by
  obtain ⟨b,hb,hb1,hD⟩ := movingRing_density_lower p hp
  obtain ⟨C,hC,hF⟩ := actualFiniteMass_uniform p hp
  obtain ⟨K,hK,hA⟩ := movingRing_atom_mass_upper p hp
  let M := actualAtomMass p
  have hM : 0<M := (actualAtomMass_pos_finite p hp).2
  let c := b^2/(64*C)
  have hc : 0<c := by positivity
  obtain ⟨N,hN⟩ := exists_nat_ge (max 2 (32*C*K/M))
  refine ⟨c,hc,N,?_⟩
  intro n hn
  have hnR : (N:ℝ)≤n := by exact_mod_cast hn
  have h2 : (2:ℝ)≤n := (le_max_left _ _).trans (hN.trans hnR)
  have hn2 : 2≤n := by exact_mod_cast h2
  have hn0 : 0<(n:ℝ) := by positivity
  have hcut : 32*C*K/M≤(n:ℝ) := (le_max_right _ _).trans (hN.trans hnR)
  have hm := actualFiniteMass_pos p hp n hn2
  let a := b/(n:ℝ)
  have ha : 0<a := by positivity
  have ha1 : a≤1 := (div_le_iff₀ hn0).2 (by linarith)
  let ψ (x : ℝ) := movingRing a x/2
  obtain ⟨hB,hL,hP⟩ := movingRing_half_test_bounds a ha.le ha1
  refine ⟨ψ,hB,hL,hP,?_⟩
  have hd := hD n hn2
  rw [←actualFiniteTest_interval n p] at hd
  have hAtom := hA a ha
  have hI : actualFiniteTest n p ψ=(1/2:ℝ)*actualFiniteTest n p (movingRing a) := by
    unfold actualFiniteTest
    have he : (fun x=>ψ x*|centeredSine n x-rateLimit x|^p)=
        (fun x=>(1/2:ℝ)*(movingRing a x*|centeredSine n x-rateLimit x|^p)) := by
      funext x
      unfold ψ
      ring
    rw [he,integral_const_mul]
    ring
  have hT : actualAtomTest p ψ=(1/2:ℝ)*actualAtomTest p (movingRing a) := by
    unfold actualAtomTest
    rw [←tsum_mul_left]
    apply tsum_congr
    intro r
    unfold actualRationalTestMass ψ
    ring
  have hsmall : a^2*K/M≤b^2/(32*C*(n:ℝ)) := by
    have hh : K/M≤(n:ℝ)/(32*C) := (le_div_iff₀ (by positivity : 0<32*C)).2 (by
      calc
        K/M*(32*C)=32*C*K/M := by ring
        _≤_ := hcut)
    calc
      _=a^2*(K/M) := by ring
      _≤a^2*((n:ℝ)/(32*C)) := mul_le_mul_of_nonneg_left hh (by positivity)
      _=_ := by unfold a; field_simp
  have hRaw : b^2/(16*C*(n:ℝ))≤actualFiniteTest n p (movingRing a)/actualFiniteMass n p := by
    have hd' : b^2/(16*(n:ℝ))≤actualFiniteTest n p (movingRing a) := hd
    have hpos : 0≤actualFiniteTest n p (movingRing a) := (by positivity : 0≤b^2/(16*(n:ℝ))).trans hd'
    calc
      _=(b^2/(16*(n:ℝ)))/C := by ring
      _≤actualFiniteTest n p (movingRing a)/C :=
        div_le_div_of_nonneg_right hd' hC.le
      _≤_ := div_le_div_of_nonneg_left hpos hm (hF n hn2)
  have hTarget : actualAtomTest p (movingRing a)/M≤b^2/(32*C*(n:ℝ)) :=
    (div_le_div_of_nonneg_right hAtom hM.le).trans hsmall
  unfold normalizedFiniteTest normalizedAtomTest
  rw [hI,hT]
  change _≤(1/2:ℝ)*actualFiniteTest n p (movingRing a)/actualFiniteMass n p-
    (1/2:ℝ)*actualAtomTest p (movingRing a)/M
  have hE : b^2/(16*C*(n:ℝ))=2*(b^2/(32*C*(n:ℝ))) := by ring
  rw [hE] at hRaw
  have hcE : c/(n:ℝ)=(1/2:ℝ)*(b^2/(32*C*(n:ℝ))) := by unfold c; ring
  rw [hcE]
  calc
    _≤(1/2:ℝ)*(actualFiniteTest n p (movingRing a)/actualFiniteMass n p-
      actualAtomTest p (movingRing a)/M) :=
        mul_le_mul_of_nonneg_left (by linarith only [hRaw,hTarget]) (by norm_num)
    _=_ := by ring

#print axioms actualFiniteMass_uniform
#print axioms actualFiniteMass_pos
#print axioms actualAtomMass_pos_finite
#print axioms normalizedTests_one
#print axioms normalizedMovingRing_lower
end SineMovingRing
