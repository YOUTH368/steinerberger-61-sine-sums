import AdaptiveActualLocalTest
import AdaptiveLocalDomination
import GeneralPAdaptivePartition
import AdaptiveExteriorActual
import AdaptiveOmittedTail
import GeneralLpUniformEnvelope
import AdaptiveLocalBudget
import ActualGeneralPWeak






/- SPDX-License-Identifier: MIT -/



set_option warningAsError true
noncomputable section
open MeasureTheory Set Finset Filter
open scoped Topology
namespace SineSquareTail
open SineGeneralP Stein61 Stein61Rate Stein61Fourier

/-- Integrability of each full finite resonant profile power, by the
previous denominator-independent envelope. -/
theorem adaptivePrefixProfile_power_integrable (M : ℕ) (r p : ℝ) (hp : 1<p) :
    Integrable (fun y : ℝ => |centeredPrefixProfile M r y|^p) volume := by
  have hm := centeredPrefixProfile_measurable M r
  have hf : Measurable (fun y : ℝ => |centeredPrefixProfile M r y|^p) := by fun_prop
  have henv := (localLpEnvelope_integrable p hp).const_mul ((2/Real.pi)^p)
  apply henv.mono' hf.aestronglyMeasurable
  have hzero : ∀ᵐ y : ℝ ∂volume, y≠0 := by rw [ae_iff]; simp
  filter_upwards [hzero] with y hy
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact centeredPrefixProfile_power_bound_uniform M r p y hp hy

def adaptiveOmittedProfileMass (n M : ℕ) (p : ℝ) (r : RationalCyclePoint) : ℝ :=
  ∫ y in (Icc (-adaptiveRescaledRadius n M r.1.den) (adaptiveRescaledRadius n M r.1.den))ᶜ,
    |centeredPrefixProfile M (rationalCycleReal r) y|^p

def adaptiveOmittedProfileConst (p : ℝ) (hp : 1<p) : ℝ :=
  (((2*Real.pi/9)*(logSinRateConst+2))^p)*(2/(p-1))+
  ((2*Real.pi/9)*‖(cosTailErrorProfile_memLp p hp).toLp cosTailErrorProfile‖)^p

theorem adaptiveOmittedProfileConst_nonneg (p : ℝ) (hp : 1<p) :
    0≤adaptiveOmittedProfileConst p hp := by
  unfold adaptiveOmittedProfileConst
  have hA : 0≤logSinRateConst+2 := by linarith [logSinRateConst_nonneg]
  exact add_nonneg
    (mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity))
    (Real.rpow_nonneg (mul_nonneg (show 0≤(2*Real.pi/9) by positivity) (show 0≤‖(cosTailErrorProfile_memLp p hp).toLp cosTailErrorProfile‖ from ENNReal.toReal_nonneg)) p)

theorem adaptiveOmittedProfile_large_bound (n M : ℕ) (p : ℝ) (hp : 1<p)
    (r : RationalCyclePoint) (hR : 1≤adaptiveRescaledRadius n M r.1.den) :
    adaptiveOmittedProfileMass n M p r≤adaptiveOmittedProfileConst p hp*
      (r.1.den:ℝ)^(-3*p)*(adaptiveRescaledRadius n M r.1.den)^(1-p) := by
  let q := r.1.den
  let R := adaptiveRescaledRadius n M q
  let B := (2*Real.pi/9)*(logSinRateConst+2)
  have hq : 0<q := Rat.den_pos r.1
  have hq0 : 0<(q:ℝ) := by exact_mod_cast hq
  have hp0 : 0<p := by linarith
  have hB : 0≤B := by
    unfold B
    exact mul_nonneg (by positivity) (by linarith [logSinRateConst_nonneg])
  have hc (m : ℕ) : ((m:ℝ)+1)*rationalCycleReal r∈Set.range (Int.cast : ℤ→ℝ) ↔ q∣m+1 :=
    modeResonant_rat_iff m r.1
  have h := resonant_prefixProfile_power_tail p hp (rationalCycleReal r) R hR q M hq hc
  change adaptiveOmittedProfileMass n M p r≤(B/(q:ℝ)^3)^p*(2*R^(1-p)/(p-1)) at h
  have hqpow : (B/(q:ℝ)^3)^p=B^p*(q:ℝ)^(-3*p) := by
    rw [Real.div_rpow hB (by positivity),← Real.rpow_natCast,← Real.rpow_mul hq0.le]
    rw [show (-3:ℝ)*p= -(3*p) by ring,Real.rpow_neg hq0.le,div_eq_mul_inv]
    norm_num
  rw [hqpow] at h
  have hK : B^p*(2/(p-1))≤adaptiveOmittedProfileConst p hp := by
    unfold adaptiveOmittedProfileConst
    exact le_add_of_nonneg_right (Real.rpow_nonneg (mul_nonneg (show 0≤(2*Real.pi/9) by positivity) (show 0≤‖(cosTailErrorProfile_memLp p hp).toLp cosTailErrorProfile‖ from ENNReal.toReal_nonneg)) p)
  calc
    _ ≤ B^p*(q:ℝ)^(-3*p)*(2*R^(1-p)/(p-1)) := h
    _ = (B^p*(2/(p-1)))*(q:ℝ)^(-3*p)*R^(1-p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK
      (Real.rpow_nonneg hq0.le _)) (Real.rpow_nonneg (le_trans zero_le_one hR) _)

theorem adaptiveOmittedProfile_small_bound (n M : ℕ) (p : ℝ) (hp : 1<p)
    (r : RationalCyclePoint) :
    adaptiveOmittedProfileMass n M p r≤adaptiveOmittedProfileConst p hp*(r.1.den:ℝ)^(-2*p) := by
  let q := r.1.den
  let D := ((2*Real.pi/9)*‖(cosTailErrorProfile_memLp p hp).toLp cosTailErrorProfile‖)^p
  have hq : 0<q := Rat.den_pos r.1
  have hq0 : 0<(q:ℝ) := by exact_mod_cast hq
  have hq1 : 1≤(q:ℝ) := by exact_mod_cast hq
  have hD : 0≤D := by unfold D; exact Real.rpow_nonneg (mul_nonneg (show 0≤(2*Real.pi/9) by positivity) (show 0≤‖(cosTailErrorProfile_memLp p hp).toLp cosTailErrorProfile‖ from ENNReal.toReal_nonneg)) p
  have hK : D≤adaptiveOmittedProfileConst p hp := by
    unfold adaptiveOmittedProfileConst
    apply le_add_of_nonneg_left
    have hA : 0≤logSinRateConst+2 := by linarith [logSinRateConst_nonneg]
    positivity
  have hc (m : ℕ) : ((m:ℝ)+1)*rationalCycleReal r∈Set.range (Int.cast : ℤ→ℝ) ↔ q∣m+1 :=
    modeResonant_rat_iff m r.1
  have hmass := resonant_prefixProfile_mass_upper p hp (rationalCycleReal r) q M hq hc
  change powerMass p (centeredPrefixProfile M (rationalCycleReal r))≤D/(q:ℝ)^(2*p+1) at hmass
  have hle : adaptiveOmittedProfileMass n M p r≤powerMass p (centeredPrefixProfile M (rationalCycleReal r)) := by
    unfold adaptiveOmittedProfileMass powerMass
    calc
      _ ≤ ∫ y in (Set.univ : Set ℝ), |centeredPrefixProfile M (rationalCycleReal r) y|^p :=
        setIntegral_mono_set (adaptivePrefixProfile_power_integrable M (rationalCycleReal r) p hp).integrableOn
          (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _) (Eventually.of_forall fun (x : ℝ) _ => Set.mem_univ x)
      _ = _ := setIntegral_univ
  calc
    _ ≤ D/(q:ℝ)^(2*p+1) := hle.trans hmass
    _ = D*(q:ℝ)^(-(2*p+1)) := by rw [Real.rpow_neg hq0.le,div_eq_mul_inv]
    _ ≤ D*(q:ℝ)^(-2*p) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)) hD
    _ ≤ _ := mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hq0.le _)

/-- Actual sum of all omitted finite-profile masses, over any finite subset
of rational labels of denominators at most M, at the exterior rate. -/
theorem adaptiveOmittedProfile_sum_bound (S : Finset RationalCyclePoint)
    (n M : ℕ) (hn : 0<n) (hM : 0<M) (hS : ∀ r∈S,r.1.den≤M)
    (p : ℝ) (hp : 1<p) :
    (∑ r∈S,adaptiveOmittedProfileMass n M p r)≤
      adaptiveOmittedProfileConst p hp*(8:ℝ)^(p-1)*powerSeriesConst (-p)*
        ((n:ℝ)^(1-p)*(M:ℝ)^(p-1)) := by
  exact adaptiveOmitted_sum_bound S n M hn hM hS p (adaptiveOmittedProfileConst p hp) hp
    (adaptiveOmittedProfileConst_nonneg p hp) (adaptiveOmittedProfileMass n M p)
    (fun r _ hr => adaptiveOmittedProfile_large_bound n M p hp r hr)
    (fun r _ _ => adaptiveOmittedProfile_small_bound n M p hp r)

#print axioms adaptiveOmittedProfile_sum_bound
end SineSquareTail

/- SPDX-License-Identifier: MIT -/


set_option warningAsError true
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61AlmostEverywhere

def adaptiveLambda (n M : ℕ) (p : ℝ) : ℝ :=
  (n:ℝ)^(1-p)*(M:ℝ)^(p-1)

theorem adaptiveLambda_nonneg (n M : ℕ) (p : ℝ) : 0≤ adaptiveLambda n M p := by
  unfold adaptiveLambda
  positivity

theorem adaptiveLambda_le_errorModel (n M : ℕ) (p : ℝ) (hp2 : p≠2) :
    adaptiveLambda n M p≤ adaptiveErrorModel n M p := by
  have h1 : 0≤denominatorPowerSum M (linearFirstExponent p) := by
    unfold denominatorPowerSum
    exact Finset.sum_nonneg fun q _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h2 : 0≤ adaptiveLinearSecondSum n M p := by
    unfold adaptiveLinearSecondSum
    exact Finset.sum_nonneg fun q _ => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (adaptiveJ_nonneg hp2)
  have h3 : 0≤denominatorPowerSum M (linearFirstExponent p)/(n:ℝ) := by positivity
  have h4 : 0≤ adaptiveLinearSecondSum n M p/(n:ℝ) := by positivity
  have h5 : 0≤1/(M:ℝ) := by positivity
  have h6 : 0≤1/(n:ℝ) := by positivity
  unfold adaptiveLambda adaptiveErrorModel
  linarith

theorem adaptiveInvCutoff_le_errorModel (n M : ℕ) (p : ℝ) (hp2 : p≠2) :
    1/(M:ℝ)≤ adaptiveErrorModel n M p := by
  have h1 : 0≤denominatorPowerSum M (linearFirstExponent p) := by
    unfold denominatorPowerSum
    exact Finset.sum_nonneg fun q _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h2 : 0≤ adaptiveLinearSecondSum n M p := by
    unfold adaptiveLinearSecondSum
    exact Finset.sum_nonneg fun q _ => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (adaptiveJ_nonneg hp2)
  have h3 : 0≤denominatorPowerSum M (linearFirstExponent p)/(n:ℝ) := by positivity
  have h4 : 0≤ adaptiveLinearSecondSum n M p/(n:ℝ) := by positivity
  have h5 : 0≤(n:ℝ)^(1-p)*(M:ℝ)^(p-1) := by positivity
  have h6 : 0≤1/(n:ℝ) := by positivity
  unfold adaptiveErrorModel
  linarith

def adaptiveProfileInnerTest (n M : ℕ) (p : ℝ) (ψ : ℝ→ℝ) (r : RationalCyclePoint) : ℝ :=
  ψ (rationalCycleReal r)*(∫ y in Icc (-adaptiveRescaledRadius n M r.1.den)
    (adaptiveRescaledRadius n M r.1.den), |centeredPrefixProfile M (rationalCycleReal r) y|^p)

/-- Exact global finite-prefix triangle: local center model, actual exterior
and omitted profile bounds are the only inputs, and no infinite series
comparison or finite center enumeration is left implicit. -/
theorem adaptive_prefix_rational_model_bound_of_bounds
    (n M : ℕ) (hn : 2≤n) (hM : 0<M) (p G L Kloc Kext Komit : ℝ)
    (hp : 1<p) (hp2 : p≠2) (hG : 0≤G) (hL : 0≤L)
    (hKloc : 0≤Kloc) (hKext : 0≤Kext) (hKomit : 0≤Komit)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (hper : Function.Periodic ψ 1) (hb : ∀ x, |ψ x|≤G)
    (hProfile : ∀ r : RationalCyclePoint, Integrable (fun y => |centeredPrefixProfile M (rationalCycleReal r) y|^p) volume)
    (hLocal : ∀ r∈adaptiveCenters M,
      |(n:ℝ)*(∫ x in adaptiveRationalWindow M r,ψ x*(|centeredErrorPrefix n M x|^p))-
        adaptiveProfileInnerTest n M p ψ r|≤(G+L)*Kloc*adaptiveCenterModel n M p r)
    (hExt : |(n:ℝ)*(∫ x in adaptiveExterior M,ψ x*(|centeredErrorPrefix n M x|^p))|≤
      G*Kext*adaptiveLambda n M p)
    (hOmit : (∑ r∈adaptiveCenters M,
      ∫ y in (Icc (-adaptiveRescaledRadius n M r.1.den) (adaptiveRescaledRadius n M r.1.den))ᶜ,
        |centeredPrefixProfile M (rationalCycleReal r) y|^p)≤Komit*adaptiveLambda n M p) :
    |(n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*(|centeredErrorPrefix n M x|^p))-
      (∑' r : RationalCyclePoint,prefixRationalAtomWeight M p ψ r)|≤
      (G+L)*(Kloc*((adaptiveMomentConst p)^(1/p)+adaptiveMomentConst p/8)+Kext+Komit)*
        adaptiveErrorModel n M p := by
  classical
  let S := adaptiveCenters M
  let X := fun r => (n:ℝ)*(∫ x in adaptiveRationalWindow M r,ψ x*(|centeredErrorPrefix n M x|^p))
  let Y := adaptiveProfileInnerTest n M p ψ
  let Z := prefixRationalAtomWeight M p ψ
  let E := (n:ℝ)*(∫ x in adaptiveExterior M,ψ x*(|centeredErrorPrefix n M x|^p))
  let T := fun r : RationalCyclePoint =>
    ∫ y in (Icc (-adaptiveRescaledRadius n M r.1.den) (adaptiveRescaledRadius n M r.1.den))ᶜ,
      |centeredPrefixProfile M (rationalCycleReal r) y|^p
  let Kmom := (adaptiveMomentConst p)^(1/p)+adaptiveMomentConst p/8
  let Q := adaptiveErrorModel n M p
  let lam := adaptiveLambda n M p
  have hS : ∀ r∈S,r.1.den≤M := fun r hr => (mem_adaptiveCenters M r).mp hr
  have hn0 : 0<n := by omega
  have hGL : 0≤G+L := add_nonneg hG hL
  have hKm : 0≤Kmom := by
    unfold Kmom
    exact add_nonneg (Real.rpow_nonneg (adaptiveMomentConst_nonneg p) _)
      (div_nonneg (adaptiveMomentConst_nonneg p) (by norm_num))
  have hQ : 0≤Q := adaptiveErrorModel_nonneg n M p hp2
  have hlam : lam≤Q := adaptiveLambda_le_errorModel n M p hp2
  have hpart : (n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*(|centeredErrorPrefix n M x|^p))=(∑ r∈S,X r)+E :=
    centeredErrorPrefix_adaptive_partition n M hn hM p hp ψ hψ hper G hG hb
  have hatom : (∑' r : RationalCyclePoint,prefixRationalAtomWeight M p ψ r)=∑ r∈S,Z r :=
    prefixRationalAtomWeight_tsum_eq_adaptiveCenters M p (by linarith : 0<p) ψ
  have hYdiff (r : RationalCyclePoint) : |Y r-Z r|≤G*T r := by
    let H := fun y : ℝ => |centeredPrefixProfile M (rationalCycleReal r) y|^p
    let U := Icc (-adaptiveRescaledRadius n M r.1.den) (adaptiveRescaledRadius n M r.1.den)
    have hsplit := integral_add_compl (s:=U) measurableSet_Icc
      (hProfile r)
    change (∫ y in U,H y)+(∫ y in Uᶜ,H y)=∫ y,H y at hsplit
    have hnonneg : 0≤T r := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
    change |ψ (rationalCycleReal r)*(∫ y in U,H y)-ψ (rationalCycleReal r)*(∫ y,H y)|≤G*T r
    rw [← hsplit,show ψ (rationalCycleReal r)*(∫ y in U,H y)-
      ψ (rationalCycleReal r)*((∫ y in U,H y)+(∫ y in Uᶜ,H y))=
      -(ψ (rationalCycleReal r)*(∫ y in Uᶜ,H y)) by ring]
    rw [abs_neg,abs_mul]
    change |ψ (rationalCycleReal r)| * |T r|≤_
    rw [abs_of_nonneg hnonneg]
    exact mul_le_mul_of_nonneg_right (hb _) hnonneg
  have hLsum : (∑ r∈S,|X r-Y r|)≤(G+L)*Kloc*Kmom*Q := by
    calc
      _ ≤ ∑ r∈S,(G+L)*Kloc*adaptiveCenterModel n M p r := Finset.sum_le_sum hLocal
      _ = ((G+L)*Kloc)*(∑ r∈S,adaptiveCenterModel n M p r) := by rw [Finset.mul_sum]
      _ ≤ ((G+L)*Kloc)*(Kmom*Q) := mul_le_mul_of_nonneg_left
        (adaptiveCenterModel_sum_bound S n M hn0 hM hS p hp hp2) (mul_nonneg hGL hKloc)
      _ = _ := by ring
  have hOsum : (∑ r∈S,|Y r-Z r|)≤(G+L)*Komit*Q := by
    calc
      _ ≤ ∑ r∈S,G*T r := Finset.sum_le_sum (fun r _ => hYdiff r)
      _ = G*(∑ r∈S,T r) := by rw [Finset.mul_sum]
      _ ≤ G*(Komit*lam) := mul_le_mul_of_nonneg_left hOmit hG
      _ ≤ (G+L)*Komit*Q := by
        have h := mul_le_mul_of_nonneg_left hlam (mul_nonneg hG hKomit)
        nlinarith [mul_nonneg (mul_nonneg hL hKomit) hQ]
  have hEsum : |E|≤(G+L)*Kext*Q := by
    refine hExt.trans ?_
    have h := mul_le_mul_of_nonneg_left hlam (mul_nonneg hG hKext)
    nlinarith [mul_nonneg (mul_nonneg hL hKext) hQ]
  rw [hpart,hatom,show (∑ r∈S,X r)+E-(∑ r∈S,Z r)=
    (∑ r∈S,(X r-Y r))+(∑ r∈S,(Y r-Z r))+E by simp only [Finset.sum_sub_distrib];ring]
  calc
    _ ≤ |∑ r∈S,(X r-Y r)|+|∑ r∈S,(Y r-Z r)|+|E| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (∑ r∈S,|X r-Y r|)+(∑ r∈S,|Y r-Z r|)+|E| :=
      add_le_add (add_le_add (Finset.abs_sum_le_sum_abs ..) (Finset.abs_sum_le_sum_abs ..)) le_rfl
    _ ≤ (G+L)*Kloc*Kmom*Q+(G+L)*Komit*Q+(G+L)*Kext*Q :=
      add_le_add (add_le_add hLsum hOsum) hEsum
    _ = _ := by dsimp [Kmom,Q];ring


#print axioms adaptiveLambda_le_errorModel
#print axioms adaptiveInvCutoff_le_errorModel
#print axioms adaptive_prefix_rational_model_bound_of_bounds
end SineSquareTail

/- SPDX-License-Identifier: MIT -/




set_option warningAsError true
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61AlmostEverywhere

def adaptiveActualA (p : ℝ) : ℝ := (2*Real.pi/9)*(logSinRateConst+2*p)
def adaptiveActualB : ℝ := (2*Real.pi/9)*(logSinRateConst+2)
def adaptiveActualE : ℝ := (2/Real.pi)*(1+Real.pi^2/24)+2

def adaptiveActualLocalConst (p : ℝ) : ℝ :=
  adaptiveLocalConst p (adaptiveActualA p) adaptiveActualB adaptiveActualE

def adaptiveActualExteriorConst (p : ℝ) : ℝ :=
  (2/Real.pi)^p*(2*(16:ℝ)^(p-1)/(p-1))

def adaptiveActualOmittedConst (p : ℝ) (hp : 1<p) : ℝ :=
  adaptiveOmittedProfileConst p hp*(8:ℝ)^(p-1)*powerSeriesConst (-p)

def adaptiveActualPrefixConst (p : ℝ) (hp : 1<p) : ℝ :=
  adaptiveActualLocalConst p*((adaptiveMomentConst p)^(1/p)+adaptiveMomentConst p/8)+
    adaptiveActualExteriorConst p+adaptiveActualOmittedConst p hp

theorem adaptiveActualLocalConst_nonneg (p : ℝ) (hp : 1<p) :
    0≤ adaptiveActualLocalConst p := by
  have hC : 0≤logSinRateConst+2*p := by linarith [logSinRateConst_nonneg]
  have hD : 0≤logSinRateConst+2 := by linarith [logSinRateConst_nonneg]
  have hA : 0≤ adaptiveActualA p := by unfold adaptiveActualA;positivity
  have hB : 0≤ adaptiveActualB := by unfold adaptiveActualB;positivity
  have hE : 0≤ adaptiveActualE := by unfold adaptiveActualE;positivity
  unfold adaptiveActualLocalConst adaptiveLocalConst
  positivity

theorem adaptiveActualConst_nonneg (p : ℝ) (hp : 1<p) :
    0≤ adaptiveActualExteriorConst p ∧ 0≤ adaptiveActualOmittedConst p hp ∧
    0≤ adaptiveActualPrefixConst p hp := by
  have hext : 0≤ adaptiveActualExteriorConst p := by unfold adaptiveActualExteriorConst;positivity
  have homit : 0≤ adaptiveActualOmittedConst p hp := by
    unfold adaptiveActualOmittedConst
    exact mul_nonneg (mul_nonneg (adaptiveOmittedProfileConst_nonneg p hp) (by positivity))
      (powerSeriesConst_nonneg _)
  refine ⟨hext,homit,?_⟩
  unfold adaptiveActualPrefixConst
  exact add_nonneg (add_nonneg
    (mul_nonneg (adaptiveActualLocalConst_nonneg p hp)
      (add_nonneg (Real.rpow_nonneg (adaptiveMomentConst_nonneg p) _)
        (div_nonneg (adaptiveMomentConst_nonneg p) (by norm_num)))) hext) homit

/-- The actual local test comparison is precisely in the denominator
weighted model controlled by the global arithmetic. -/
theorem adaptiveActual_window_model_bound (n M : ℕ) (hn : 2≤n) (hM : 0<M)
    (r : RationalCyclePoint) (p G L : ℝ) (hp : 1<p) (hp2 : p≠2)
    (hG : 0≤G) (hL : 0≤L) (ψ : ℝ→ℝ) (hψ : Measurable ψ)
    (hb : ∀ x, |ψ x|≤G) (hLip : ∀ x z, |ψ x-ψ z|≤L*|x-z|) :
    |(n:ℝ)*(∫ x in adaptiveRationalWindow M r,ψ x*(|centeredErrorPrefix n M x|^p))-
      adaptiveProfileInnerTest n M p ψ r|≤
      (G+L)*adaptiveActualLocalConst p*adaptiveCenterModel n M p r := by
  let q := r.1.den
  let A := adaptiveActualA p
  let B := adaptiveActualB
  let E := adaptiveActualE
  have hn0 : 0<n := by omega
  have hA : 0≤A := by
    have hC : 0≤logSinRateConst+2*p := by linarith [logSinRateConst_nonneg]
    unfold A adaptiveActualA
    positivity
  have hB : 0≤B := by
    have hC : 0≤logSinRateConst+2 := by linarith [logSinRateConst_nonneg]
    unfold B adaptiveActualB
    positivity
  have hE : 0≤E := by unfold E adaptiveActualE;positivity
  have hR : (n:ℝ)*adaptiveRadius M r.1.den=adaptiveRescaledRadius n M r.1.den := by
    unfold adaptiveRadius adaptiveRescaledRadius
    ring
  have hAq : ((2*Real.pi/9)/(r.1.den:ℝ)^2)*(logSinRateConst+2*p)=((2*Real.pi/9)*(logSinRateConst+2*p))/(r.1.den:ℝ)^2 := by
    ring
  have h := adaptiveRationalWindow_actual_test_error n M hn hM r p G L hp hp2 hG hL ψ hψ hb hLip
  dsimp only at h
  rw [hR,hAq] at h
  change |(n:ℝ)*(∫ x in adaptiveRationalWindow M r,ψ x*(|centeredErrorPrefix n M x|^p))-
    adaptiveProfileInnerTest n M p ψ r|≤_
  have he : |(n:ℝ)*(∫ x in adaptiveRationalWindow M r,ψ x*(|centeredErrorPrefix n M x|^p))-
      adaptiveProfileInnerTest n M p ψ r|≤
    G*(p*2^(p-1))*((E/(n:ℝ)*adaptiveCenterD M r)*
      (4*p*(A/(q:ℝ)^2)^(p-1)/(p+1)+2*(B/(q:ℝ)^3)^(p-1)*adaptiveJ p (adaptiveRescaledRadius n M q))+
      2*adaptiveRescaledRadius n M q*(E/(n:ℝ)*adaptiveCenterD M r)^p)+
      (L/(n:ℝ))*(4*(A/(q:ℝ)^2)^p/3+2*(B/(q:ℝ)^3)^p*adaptiveJ p (adaptiveRescaledRadius n M q)) := by
    simpa only [adaptiveProfileInnerTest,q,adaptiveJ,A,B,E,adaptiveActualA,adaptiveActualB,adaptiveActualE,mul_div_assoc] using h
  exact he.trans (adaptiveLocal_compare_model n M hn0 r p A B E G L hp hp2 hA hB hE hG hL)

/-- Actual finite Fourier-prefix discrepancy, globally assembled with
adaptive partition, local midpoint bounds, exterior and omitted tails. -/
theorem adaptive_actual_prefix_model_bound (n M : ℕ) (hn : 2≤n) (hM : 0<M)
    (p G L : ℝ) (hp : 1<p) (hp2 : p≠2) (hG : 0≤G) (hL : 0≤L)
    (ψ : ℝ→ℝ) (hψ : Continuous ψ) (hper : Function.Periodic ψ 1)
    (hb : ∀ x, |ψ x|≤G) (hLip : ∀ x z, |ψ x-ψ z|≤L*|x-z|) :
    |(n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*(|centeredErrorPrefix n M x|^p))-
      (∑' r : RationalCyclePoint,prefixRationalAtomWeight M p ψ r)|≤(G+L)*adaptiveActualPrefixConst p hp*adaptiveErrorModel n M p := by
  obtain ⟨hExt,hOmit,_⟩ := adaptiveActualConst_nonneg p hp
  have hLocal := adaptiveActualLocalConst_nonneg p hp
  refine adaptive_prefix_rational_model_bound_of_bounds n M hn hM p G L
    (adaptiveActualLocalConst p) (adaptiveActualExteriorConst p) (adaptiveActualOmittedConst p hp)
    hp hp2 hG hL hLocal hExt hOmit ψ hψ.measurable hper hb
    (fun r => adaptivePrefixProfile_power_integrable M (rationalCycleReal r) p hp) ?_ ?_ ?_
  · intro r _
    exact adaptiveActual_window_model_bound n M hn hM r p G L hp hp2 hG hL ψ hψ.measurable hb hLip
  · simpa only [adaptiveActualExteriorConst,adaptiveLambda,mul_assoc] using
      adaptiveExterior_actual_integral_bound n M hn hM p G hp hG ψ hψ.measurable hb
  · exact adaptiveOmittedProfile_sum_bound (adaptiveCenters M) n M (by omega) hM
      (fun r hr => (mem_adaptiveCenters M r).mp hr) p hp


#print axioms adaptiveActual_window_model_bound
#print axioms adaptive_actual_prefix_model_bound
end SineSquareTail

/- SPDX-License-Identifier: MIT -/


set_option warningAsError true
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61AlmostEverywhere

def adaptiveWeakActualLimit (p : ℝ) (ψ : ℝ→ℝ) : ℝ :=
  ∑' r : RationalCyclePoint, actualRationalTestMass p ψ r

def adaptiveWeakPrefixLimit (M : ℕ) (p : ℝ) (ψ : ℝ→ℝ) : ℝ :=
  ∑' r : RationalCyclePoint, prefixRationalAtomWeight M p ψ r

/-- Narrow exact limit transfer without importing the old quantitative
uniform-window theorem. -/
theorem adaptive_limit_prefix_difference (M : ℕ) (p : ℝ) (hp : 1<p)
    (ψ : ℝ→ℝ) (hψ : Continuous ψ) (hper : Function.Periodic ψ 1)
    (G : ℝ) (hG : 0≤G) (hb : ∀ x,|ψ x|≤G) :
    |adaptiveWeakActualLimit p ψ-adaptiveWeakPrefixLimit M p ψ|≤
      (G*p*actualLpUniformConst p*(3*actualLpUniformConst p)^(p-1))/(2*(M:ℝ)+1) := by
  have ha := actual_general_p_weak_circle p hp ψ hψ hper G hG hb
  have hprefix := centeredErrorPrefix_cycle_tendsto M p hp ψ hψ hper G hG hb
  rw [prefix_cycle_sum_eq_rational_tsum M p (by linarith)] at hprefix
  have h := (ha.sub hprefix).abs
  apply le_of_tendsto h
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have h' := actual_density_prefix_uniform_n n M hn p hp ψ hψ.measurable G hG hb
  simpa only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),unitLebesgue] using h'

/-- Uniform all-n error bound from M=0 in the exact density and weak-limit
prefix transfer. This supplies the finitely many small n at the end of an
eventual optimized cutoff theorem. -/
theorem adaptive_actual_discrepancy_uniform (n : ℕ) (hn : 2≤n)
    (p G : ℝ) (hp : 1<p) (hG : 0≤G) (ψ : ℝ→ℝ) (hψ : Continuous ψ)
    (hper : Function.Periodic ψ 1) (hb : ∀ x,|ψ x|≤G) :
    |(n:ℝ)*(∫ x in (0:ℝ)..1, ψ x*|centeredSine n x-rateLimit x|^p)-
        adaptiveWeakActualLimit p ψ|≤
      2*G*p*actualLpUniformConst p*(3*actualLpUniformConst p)^(p-1) := by
  have h1 := actual_density_prefix_uniform_n n 0 hn p hp ψ hψ.measurable G hG hb
  have h2 := adaptive_limit_prefix_difference 0 p hp ψ hψ hper G hG hb
  have hprefix : adaptiveWeakPrefixLimit 0 p ψ=0 := by
    unfold adaptiveWeakPrefixLimit
    have h : (fun r : RationalCyclePoint => prefixRationalAtomWeight 0 p ψ r)=0 := by
      funext r
      unfold prefixRationalAtomWeight centeredPrefixProfile
      simp [Real.zero_rpow (by linarith : p≠0)]
    rw [h]
    change (∑' (_ : RationalCyclePoint), (0:ℝ))=0
    exact tsum_zero
  rw [hprefix,sub_zero] at h2
  have h1' : |(n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|centeredSine n x-rateLimit x|^p)|≤
      G*p*actualLpUniformConst p*(3*actualLpUniformConst p)^(p-1) := by
    simpa only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),unitLebesgue,
      centeredErrorPrefix,Finset.range_zero,Finset.sum_empty,mul_zero,Real.zero_rpow (by linarith : p≠0),
      abs_zero,integral_zero,sub_zero,Nat.cast_zero,zero_add,div_one] using h1
  have h2' : |adaptiveWeakActualLimit p ψ|≤G*p*actualLpUniformConst p*(3*actualLpUniformConst p)^(p-1) := by
    simpa only [Nat.cast_zero,mul_zero,zero_add,div_one] using h2
  rw [sub_eq_add_neg]
  exact (abs_add_le _ _).trans (by
    rw [abs_neg]
    exact (add_le_add h1' h2').trans_eq (by ring))

/-- Exact full-model transfer from the rationally indexed finite-prefix
actual discrepancy, adding only a fixed multiple of the model's 1/M term. -/
theorem adaptive_full_model_of_prefix_model (n M : ℕ) (hn : 2≤n) (hM : 0<M)
    (p G L K : ℝ) (hp : 1<p) (hp2 : p≠2) (hG : 0≤G) (hL : 0≤L) (_hK : 0≤K)
    (ψ : ℝ→ℝ) (hψ : Continuous ψ) (hper : Function.Periodic ψ 1) (hb : ∀ x,|ψ x|≤G)
    (hprefix :
      |(n:ℝ)*(∫ x in (0:ℝ)..1, ψ x*|centeredErrorPrefix n M x|^p)-
          ∑' r : RationalCyclePoint,prefixRationalAtomWeight M p ψ r|≤
        K*(G+L)*adaptiveErrorModel n M p) :
    |(n:ℝ)*(∫ x in (0:ℝ)..1, ψ x*|centeredSine n x-rateLimit x|^p)-
        adaptiveWeakActualLimit p ψ|≤
      (K+2*p*actualLpUniformConst p*(3*actualLpUniformConst p)^(p-1))*
        (G+L)*adaptiveErrorModel n M p := by
  let P := p*actualLpUniformConst p*(3*actualLpUniformConst p)^(p-1)
  let J := G*P/(2*(M:ℝ)+1)
  let F := (n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|centeredSine n x-rateLimit x|^p)
  let Q := (n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|centeredErrorPrefix n M x|^p)
  let U := adaptiveWeakActualLimit p ψ
  let V := adaptiveWeakPrefixLimit M p ψ
  have hM0 : 0<(M:ℝ) := by exact_mod_cast hM
  have hP : 0≤P := by
    have h := scaled_actual_error_memLp_bound n hn p hp
    have hC : 0≤actualLpUniformConst p := lpNorm_nonneg.trans h.2
    unfold P
    positivity
  have hV : V= ∑' r : RationalCyclePoint,prefixRationalAtomWeight M p ψ r := rfl
  have h1 : |F-Q|≤J := by
    have h := actual_density_prefix_uniform_n n M hn p hp ψ hψ.measurable G hG hb
    unfold F Q J P
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
      intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    simpa only [unitLebesgue,mul_assoc] using h
  have h2 : |Q-V|≤K*(G+L)*adaptiveErrorModel n M p := by simpa only [Q,hV] using hprefix
  have h3 : |V-U|≤J := by
    rw [abs_sub_comm]
    unfold U V J P
    simpa only [mul_assoc] using adaptive_limit_prefix_difference M p hp ψ hψ hper G hG hb
  have hmodel : 1/(M:ℝ)≤adaptiveErrorModel n M p := by
    have h1' : 0≤(n:ℝ)^(1-p)*(M:ℝ)^(p-1) := by positivity
    have h2' : 0≤denominatorPowerSum M (linearFirstExponent p)/(n:ℝ) :=
      div_nonneg (Finset.sum_nonneg fun q _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
    have h3' : 0≤adaptiveLinearSecondSum n M p/(n:ℝ) := by
      unfold adaptiveLinearSecondSum
      exact div_nonneg (Finset.sum_nonneg fun q _ => mul_nonneg
        (Real.rpow_nonneg (Nat.cast_nonneg _) _) (adaptiveJ_nonneg hp2)) (Nat.cast_nonneg _)
    have h4' : 0≤1/(n:ℝ) := by positivity
    unfold adaptiveErrorModel
    linarith
  have hJ : J≤P*(G+L)*adaptiveErrorModel n M p := by
    unfold J
    calc
      _ ≤ G*P/(M:ℝ) := div_le_div_of_nonneg_left (mul_nonneg hG hP) hM0 (by linarith)
      _ = P*G*(1/(M:ℝ)) := by ring
      _ ≤ P*(G+L)*(1/(M:ℝ)) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hL) hP) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hmodel (mul_nonneg hP (add_nonneg hG hL))
  change |F-U|≤_
  rw [show F-U=(F-Q)+(Q-V)+(V-U) by ring]
  calc
    _ ≤ |F-Q|+|Q-V|+|V-U| := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ J+K*(G+L)*adaptiveErrorModel n M p+J := add_le_add (add_le_add h1 h2) h3
    _ ≤ (K+2*P)*(G+L)*adaptiveErrorModel n M p := by linarith
    _ = _ := by unfold P; ring

/-- All n≥2 follow from the actual adaptive-model estimate on the valid
cutoff range, plus the small-n uniform density bound. Constants depend
only on p, never on the test, G,L or n. -/
theorem adaptive_actual_rate_of_model (p : ℝ) (hp : 1<p) (hp2 : p≠2)
    (K : ℝ) (hK : 0≤K)
    (hmodel : ∀ (n : ℕ), 2≤n → 8≤(n:ℝ)^(adaptiveExponent p) →
      4≤(n:ℝ)^(1-adaptiveExponent p) →
      ∀ (ψ : ℝ→ℝ), Continuous ψ → Function.Periodic ψ 1 →
      ∀ G L : ℝ,0≤G → 0≤L → (∀x,|ψ x|≤G) →
        (∀ x z,|ψ x-ψ z|≤L*|x-z|) →
      |(n:ℝ)*(∫ x in (0:ℝ)..1, ψ x*|centeredSine n x-rateLimit x|^p)-
        adaptiveWeakActualLimit p ψ| ≤
        K*(G+L)*adaptiveErrorModel n (adaptiveModeCutoff n p) p) :
    ∃ C : ℝ,0<C ∧ ∀ n : ℕ,2≤n →
      ∀ (ψ : ℝ→ℝ), Continuous ψ → Function.Periodic ψ 1 →
      ∀ G L : ℝ,0≤G → 0≤L → (∀x,|ψ x|≤G) →
        (∀ x z,|ψ x-ψ z|≤L*|x-z|) →
      |(n:ℝ)*(∫ x in (0:ℝ)..1, ψ x*|centeredSine n x-rateLimit x|^p)-
        adaptiveWeakActualLimit p ψ|≤C*(G+L)*(n:ℝ)^(-adaptiveExponent p) := by
  let α := adaptiveExponent p
  obtain ⟨hα,hα1,_,_,_,_⟩ := adaptiveExponent_arithmetic p hp
  change 0<α at hα
  change α<1 at hα1
  obtain ⟨C0,hC0,hmodel0⟩ := adaptiveErrorModel_eventual_rate hp hp2
  have hnα := (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have hnβ := (tendsto_rpow_atTop (show 0<1-α by linarith)).comp tendsto_natCast_atTop_atTop
  have h8 : ∀ᶠ n : ℕ in atTop,8≤(n:ℝ)^α := hnα.eventually (eventually_ge_atTop 8)
  have h4 : ∀ᶠ n : ℕ in atTop,4≤(n:ℝ)^(1-α) := hnβ.eventually (eventually_ge_atTop 4)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((h8.and h4).and hmodel0)
  let U := 2*p*actualLpUniformConst p*(3*actualLpUniformConst p)^(p-1)
  have hU0 : 0≤U := by
    have h := scaled_actual_error_memLp_bound 2 le_rfl p hp
    have hC : 0≤actualLpUniformConst p := lpNorm_nonneg.trans h.2
    unfold U
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hC)
      (Real.rpow_nonneg (by positivity) _)
  let C := 1+K*C0+U*((N+1:ℕ):ℝ)^α
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro n hn ψ hψ hper G L hG hL hb hlip
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hGL : 0≤G+L := add_nonneg hG hL
  have hscale : 0<(n:ℝ)^(-α) := Real.rpow_pos_of_pos hn0 _
  by_cases hlarge : N≤n
  · obtain ⟨⟨hn8,hn4⟩,herr⟩ := hN n hlarge
    have he := hmodel n hn hn8 hn4 ψ hψ hper G L hG hL hb hlip
    calc
      _ ≤ K*(G+L)*(C0*(n:ℝ)^(-α)) := he.trans
        (mul_le_mul_of_nonneg_left herr (mul_nonneg hK hGL))
      _ = (K*C0)*(G+L)*(n:ℝ)^(-α) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by unfold C; linarith [mul_nonneg hU0 (Real.rpow_nonneg (Nat.cast_nonneg (N+1)) α)]) hGL) hscale.le
  · have hsmall := adaptive_actual_discrepancy_uniform n hn p G hp hG ψ hψ hper hb
    have hbound : |(n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|centeredSine n x-rateLimit x|^p)-
        adaptiveWeakActualLimit p ψ|≤U*(G+L) := by
      refine hsmall.trans ?_
      have he : 2*G*p*actualLpUniformConst p*(3*actualLpUniformConst p)^(p-1)=U*G := by
        unfold U
        ring
      rw [he]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hL) hU0
    have hnN : (n:ℝ)≤((N+1:ℕ):ℝ) := by exact_mod_cast (show n≤N+1 by omega)
    have hpow : (n:ℝ)^α≤((N+1:ℕ):ℝ)^α := Real.rpow_le_rpow hn0.le hnN hα.le
    have hfactor : 1≤((N+1:ℕ):ℝ)^α*(n:ℝ)^(-α) := by
      rw [Real.rpow_neg hn0.le,← div_eq_mul_inv]
      exact (le_div_iff₀ (Real.rpow_pos_of_pos hn0 α)).2 (by simpa only [one_mul] using hpow)
    have hCsmall : U*((N+1:ℕ):ℝ)^α≤C := by unfold C; nlinarith [mul_nonneg hK hC0.le]
    calc
      _ ≤ U*(G+L) := hbound
      _ ≤ U*(G+L)*(((N+1:ℕ):ℝ)^α*(n:ℝ)^(-α)) :=
        le_mul_of_one_le_right (mul_nonneg hU0 hGL) hfactor
      _ = (U*((N+1:ℕ):ℝ)^α)*(G+L)*(n:ℝ)^(-α) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCsmall hGL) hscale.le

#print axioms adaptive_full_model_of_prefix_model
#print axioms adaptive_actual_discrepancy_uniform
#print axioms adaptive_actual_rate_of_model
end SineSquareTail

/- SPDX-License-Identifier: MIT -/


set_option warningAsError true
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61AlmostEverywhere

/-- Actual normalized general-p weak convergence has exponent (p−1)/p
against bounded, real Lipschitz, one-periodic tests, for all n≥2.
The quadratic case is separately covered by the stronger p=2 theorem. -/
theorem actual_general_p_adaptive_rate (p : ℝ) (hp : 1<p) (hp2 : p≠2) :
    ∃ C : ℝ,0<C ∧ ∀ n : ℕ,2≤n →
      ∀ (ψ : ℝ→ℝ), Continuous ψ → Function.Periodic ψ 1 →
      ∀ G L : ℝ,0≤G → 0≤L → (∀ x, |ψ x|≤G) →
        (∀ x z, |ψ x-ψ z|≤L*|x-z|) →
      |(n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*(|centeredSine n x-rateLimit x|^p))-
        (∑' r : RationalCyclePoint,actualRationalTestMass p ψ r)|≤
        C*(G+L)*(n:ℝ)^(-((p-1)/p)) := by
  let K := adaptiveActualPrefixConst p hp
  let P := p*actualLpUniformConst p*(3*actualLpUniformConst p)^(p-1)
  have hK : 0≤K := (adaptiveActualConst_nonneg p hp).2.2
  have hU : 0≤actualLpUniformConst p := by
    have h := scaled_actual_error_memLp_bound 2 le_rfl p hp
    exact lpNorm_nonneg.trans h.2
  have hP : 0≤P := by unfold P;positivity
  have hKP : 0≤K+2*P := by positivity
  change ∃ C : ℝ,0<C ∧ ∀ n : ℕ,2≤n →
      ∀ (ψ : ℝ→ℝ), Continuous ψ → Function.Periodic ψ 1 →
      ∀ G L : ℝ,0≤G → 0≤L → (∀ x, |ψ x|≤G) →
        (∀ x z, |ψ x-ψ z|≤L*|x-z|) →
      |(n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*(|centeredSine n x-rateLimit x|^p))-
        adaptiveWeakActualLimit p ψ|≤
        C*(G+L)*(n:ℝ)^(-adaptiveExponent p)
  apply adaptive_actual_rate_of_model p hp hp2 (K+2*P) hKP
  intro n hn h8 h4 ψ hψ hper G L hG hL hb hLip
  let M := adaptiveModeCutoff n p
  have hM : 0<M := (adaptive_cutoff_constraints n (by omega) p hp h8 h4).1
  have hprefix := adaptive_actual_prefix_model_bound n M hn hM p G L hp hp2 hG hL ψ hψ hper hb hLip
  rw [mul_comm (G+L) (adaptiveActualPrefixConst p hp)] at hprefix
  have hmodel := adaptive_full_model_of_prefix_model n M hn hM p G L K hp hp2 hG hL hK ψ hψ hper hb hprefix
  simpa only [M,K,P,mul_assoc] using hmodel

#print axioms actual_general_p_adaptive_rate
end SineSquareTail
