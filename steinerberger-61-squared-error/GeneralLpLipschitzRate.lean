/- SPDX-License-Identifier: MIT -/
import GeneralLpPrefixIntegrable
import GeneralLpUniformEnvelope
import GeneralLpLocalIntegralRate
import GeneralLpQuantGeometry
import GeneralLpCutoffArithmetic
import ActualGeneralPWeak
import ActualPDensityTransfer
import Mathlib.Analysis.SpecialFunctions.Pow.Real
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

/-- Exact partition-assembly inequality for the actual finite Fourier-prefix
density. Local integral estimates are explicit premises; the off-window
estimate follows from the actual oscillatory-tail far bound. -/
theorem centeredErrorPrefix_finite_partition_rate_core
    (M n : ℕ) (hn : 2≤n) (p δ κ a : ℝ)
    (hp : 1<p) (hδ : 0<δ) (hκ : 0<κ)
    (S : Finset ℝ)
    (hsub : ∀ r∈S, Ioc (r-δ) (r+δ)⊆Ioc a (a+1))
    (hdisj : Set.PairwiseDisjoint (↑S : Set ℝ) (fun r => Ioc (r-δ) (r+δ)))
    (houter : ∀ x∈Ioc a (a+1) \ (⋃ r∈S,Ioc (r-δ) (r+δ)),
      ∀ m<M, κ≤circleGap (((m:ℝ)+1)*x))
    (ψ : ℝ→ℝ) (hψ : Continuous ψ) (G : ℝ) (hG : 0≤G)
    (hb : ∀ x, |ψ x|≤G)
    (H : ℝ)
    (hlocal : ∀ r∈S, |(n:ℝ)*(∫ x in r-δ..r+δ,ψ x*|centeredErrorPrefix n M x|^p)-
      ψ r*(∫ y, |centeredPrefixProfile M r y|^p)|≤H) :
    |(n:ℝ)*(∫ x in a..a+1,ψ x*|centeredErrorPrefix n M x|^p) -
      (∑ r∈S,ψ r*(∫ y, |centeredPrefixProfile M r y|^p))| ≤
      (S.card:ℝ)*H+(n:ℝ)*G*(2/(Real.pi*κ*(n:ℝ)))^p := by
  let W (r : ℝ) := Ioc (r-δ) (r+δ)
  let U := ⋃ r∈S,W r
  let K := Ioc a (a+1) \ U
  let f : ℝ→ℝ := fun x => ψ x*|centeredErrorPrefix n M x|^p
  have hnR : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hp0 : 0<p := by linarith
  have hab : a≤a+1 := by linarith
  have hU : MeasurableSet U := Finset.measurableSet_biUnion _ (fun r _ => measurableSet_Ioc)
  have hK : MeasurableSet K := measurableSet_Ioc.diff hU
  have hUsub : U⊆Ioc a (a+1) := by
    intro x hx
    simp only [U,Set.mem_iUnion] at hx
    obtain ⟨r,hr,hx'⟩ := hx
    exact hsub r hr hx'
  have hf : IntegrableOn f (Ioc a (a+1)) volume :=
    centeredErrorPrefix_power_mul_integrableOn_Ioc n M hn p hp a (a+1) hab ψ hψ.measurable G hG hb
  have hsplit := integral_inter_add_sdiff hU hf
  rw [Set.inter_eq_self_of_subset_right hUsub] at hsplit
  have hsum := integral_biUnion_finset S (s:=W) (fun _ _ => measurableSet_Ioc) hdisj
    (fun r hr => hf.mono_set (hsub r hr))
  change (∫ x in U,f x)=_ at hsum
  change (∫ x in U,f x)+(∫ x in K,f x)=(∫ x in Ioc a (a+1),f x) at hsplit
  rw [hsum] at hsplit
  have hlocal' (r : ℝ) (hr : r∈S) :
      |(n:ℝ)*(∫ x in W r,f x)-ψ r*(∫ y, |centeredPrefixProfile M r y|^p)|≤H := by
    simpa only [intervalIntegral.integral_of_le (by linarith : r-δ≤r+δ)] using hlocal r hr
  let C := G*(2/(Real.pi*κ*(n:ℝ)))^p
  have hC : 0≤C := by dsimp [C];positivity
  have hKsub : K⊆Ioc a (a+1) := Set.sdiff_subset
  have hmass : volume K≤1 := by
    refine (measure_mono hKsub).trans ?_
    rw [Real.volume_Ioc,show a+1-a=1 by ring,ENNReal.ofReal_one]
  have hconst : IntegrableOn (fun _ : ℝ => C) K volume :=
    integrableOn_const (hmass.trans_lt ENNReal.one_lt_top).ne
  have hfo : IntegrableOn f K volume := hf.mono_set hKsub
  have hfo' : IntegrableOn (fun x => |f x|) K volume := by
    change Integrable (fun x => |f x|) (volume.restrict K)
    simpa only [Real.norm_eq_abs] using hfo.norm
  have houterI : |∫ x in K,f x|≤C := by
    refine abs_integral_le_integral_abs.trans ?_
    refine (integral_mono_ae hfo' hconst ?_).trans ?_
    · filter_upwards [ae_restrict_mem hK] with x hx
      have h := weighted_prefix_abs_le M (fun m => cosTailError n (((m:ℝ)+1)*x)) (1/(κ*(n:ℝ)))
        (by positivity) (fun m hm => cosTailError_far_le_inv n (by omega) _ κ hκ (houter x hx m hm))
      have hh : |centeredErrorPrefix n M x|≤2/(Real.pi*κ*(n:ℝ)) := by
        unfold centeredErrorPrefix
        exact h.trans_eq (by ring)
      dsimp [f,C]
      rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact mul_le_mul (hb x) (Real.rpow_le_rpow (abs_nonneg _) hh hp0.le)
        (Real.rpow_nonneg (abs_nonneg _) _) hG
    · rw [integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul]
      have h := ENNReal.toReal_mono (by norm_num : (1:ℝ≥0∞)≠⊤) hmass
      rw [ENNReal.toReal_one] at h
      exact (mul_le_mul_of_nonneg_right h hC).trans_eq (one_mul _)
  rw [intervalIntegral.integral_of_le hab,← hsplit,mul_add,Finset.mul_sum]
  change |(∑ r∈S,(n:ℝ)*(∫ x in W r,f x))+(n:ℝ)*(∫ x in K,f x) -
      (∑ r∈S,ψ r*(∫ y,|centeredPrefixProfile M r y|^p))|≤_
  rw [add_sub_right_comm,← Finset.sum_sub_distrib]
  calc
    _ ≤ |∑ r∈S,((n:ℝ)*(∫ x in W r,f x)-ψ r*(∫ y,|centeredPrefixProfile M r y|^p))|+
        |(n:ℝ)*(∫ x in K,f x)| := abs_add_le _ _
    _ ≤ (∑ r∈S,|(n:ℝ)*(∫ x in W r,f x)-ψ r*(∫ y,|centeredPrefixProfile M r y|^p)|)+
        (n:ℝ)*C := by
      apply add_le_add
      · simpa only [Real.norm_eq_abs] using norm_sum_le S (fun r =>
          (n:ℝ)*(∫ x in W r,f x)-ψ r*(∫ y,|centeredPrefixProfile M r y|^p))
      · rw [abs_mul,abs_of_pos hnR]
        exact mul_le_mul_of_nonneg_left houterI hnR.le
    _ ≤ (∑ _r∈S,H)+(n:ℝ)*C := add_le_add (Finset.sum_le_sum hlocal') le_rfl
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul];dsimp [C];ring


#print axioms centeredErrorPrefix_finite_partition_rate_core
end SineSquareTail

set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61AlmostEverywhere

def finitePrefixCycleLimit (M : ℕ) (p : ℝ) (ψ : ℝ→ℝ) : ℝ :=
  ∑ r∈prefixResonantCenters M (prefixCycleShift M) (prefixCycleShift M+1),
    ψ r*(∫ y,|centeredPrefixProfile M r y|^p)

/-- Actual explicit finite-cutoff bound for one full period, using rational
window geometry at scales 1/(8M²), 1/(2M). -/
theorem centeredErrorPrefix_cycle_rate (M n : ℕ) (hM : 0<M) (hn : 2≤n)
    (hnM : 2*M≤n) (p R : ℝ) (hp : 1<p) (hR : 1≤R)
    (hRwin : R≤(n:ℝ)*quantitativeWindowRadius M)
    (ψ : ℝ→ℝ) (hψ : Continuous ψ) (hper : Function.Periodic ψ 1)
    (G L : ℝ) (hG : 0≤G) (hL : 0≤L) (hb : ∀x, |ψ x|≤G)
    (hlip : ∀x z, |ψ x-ψ z|≤L*|x-z|) :
    let B : ℝ := 2/Real.pi
    let A : ℝ := G*p*B^(p-1)*prefixMicroscopicError M n (quantitativeWindowGap M) R
    let D : ℝ := L*(R/(n:ℝ))*B^p
    |(n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|centeredErrorPrefix n M x|^p)-finitePrefixCycleLimit M p ψ|≤
      (M:ℝ)^2*(A*(2*R)+(A+D)*(4*(logSinRateConst+2*p)^p+2/(p-1))+
        (2*G*B^p)*(2*R^(1-p)/(p-1)))+
      (n:ℝ)*G*(2/(Real.pi*quantitativeWindowRadius M*(n:ℝ)))^p := by
  let a := prefixCycleShift M
  let δ := quantitativeWindowRadius M
  let c := quantitativeWindowGap M
  let S := prefixResonantCenters M a (a+1)
  let B := 2/Real.pi
  let A := G*p*B^(p-1)*prefixMicroscopicError M n c R
  let D := L*(R/(n:ℝ))*B^p
  let H := A*(2*R)+(A+D)*(4*(logSinRateConst+2*p)^p+2/(p-1))+
      (2*G*B^p)*(2*R^(1-p)/(p-1))
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hM0 : 0<(M:ℝ) := Nat.cast_pos.mpr hM
  have hR0 : 0≤R := by linarith
  have hconst : 0≤logSinRateConst+2*p := by linarith [logSinRateConst_nonneg]
  have hδ := quantitativeWindowRadius_pos M hM
  have hc := quantitativeWindowGap_pos M hM
  have hcδ := quantitativeWindowRadius_le_gap M hM
  have hcn : 1≤c*(n:ℝ) := by
    dsimp [c,quantitativeWindowGap]
    rw [one_div,mul_comm,← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).2
    simpa only [one_mul] using (show 2*(M:ℝ)≤n by exact_mod_cast hnM)
  have hsep : ∀ r∈S,localWindowSeparation M r δ c :=
    fun r hr => prefix_resonantCycle_quantitative_separation M hM r hr
  have hsub : ∀ r∈S,Ioc (r-δ) (r+δ)⊆Ioc a (a+1) := by
    intro r hr x hx
    have h := prefix_resonantCycle_quantitative_inside M hM r hr
    exact ⟨h.1.trans hx.1,hx.2.trans h.2.le⟩
  have hdisj := prefix_resonantCycle_quantitative_disjoint M hM
  have houter := fun x hx => prefix_resonantCycle_quantitative_outer_gap M hM x hx
  have h := centeredErrorPrefix_finite_partition_rate_core M n hn p δ δ a hp hδ hδ
    S hsub hdisj houter ψ hψ G hG hb H (fun r hr =>
      centeredErrorPrefix_local_integral_rate M n hM (by omega) p r δ c R hp hδ hc hR
        (hsep r hr) hcδ hcn hRwin ψ hψ G L hG hL hb hlip)
  have hcard : (S.card:ℝ)≤(M:ℝ)^2 := by exact_mod_cast prefix_resonantCycle_card_le_square M
  have hf : Function.Periodic (fun x => ψ x*|centeredErrorPrefix n M x|^p) 1 := by
    intro x
    change ψ (x+1)*|centeredErrorPrefix n M (x+1)|^p=ψ x*|centeredErrorPrefix n M x|^p
    rw [hper x,centeredErrorPrefix_periodic n M x]
  rw [hf.intervalIntegral_add_eq a 0,zero_add] at h
  have hA : 0≤A := by
    dsimp [A,prefixMicroscopicError,B]; positivity [kernelMicroscopicConst_pos]
  have hD : 0≤D := by dsimp [D,B];positivity
  have hH : 0≤H := by dsimp [H,B];positivity
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hcard hH) le_rfl)

#print axioms centeredErrorPrefix_cycle_rate
end SineSquareTail

set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61AlmostEverywhere

def actualRationalWeakLimit (p : ℝ) (ψ : ℝ→ℝ) : ℝ :=
  ∑' r : RationalCyclePoint, actualRationalTestMass p ψ r

/-- Uniform actual density transfer also bounds the difference of exact
limiting rational measures, by taking n→∞. -/
theorem actual_limit_prefix_difference (M : ℕ) (p : ℝ) (hp : 1<p)
    (ψ : ℝ→ℝ) (hψ : Continuous ψ) (hper : Function.Periodic ψ 1)
    (G : ℝ) (hG : 0≤G) (hb : ∀x, |ψ x|≤G) :
    |actualRationalWeakLimit p ψ-finitePrefixCycleLimit M p ψ| ≤
    (G*p*actualLpUniformConst p*(3*actualLpUniformConst p)^(p-1))/(2*(M:ℝ)+1) := by
  have ha := actual_general_p_weak_circle p hp ψ hψ hper G hG hb
  have hprefix := centeredErrorPrefix_cycle_tendsto M p hp ψ hψ hper G hG hb
  have h := (ha.sub hprefix).abs
  apply le_of_tendsto h
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have h' := actual_density_prefix_uniform_n n M hn p hp ψ hψ.measurable G hG hb
  simpa only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),unitLebesgue] using h'

/-- Explicit finite-n bound on the full actual weak law. All p>1, all bounded
Lipschitz periodic tests. Cutoffs M,R are freely selectable under stated
elementary size conditions. -/
theorem actual_general_p_discrepancy_cutoff (M n : ℕ) (hM : 0<M) (hn : 2≤n)
    (hnM : 2*M≤n) (p R : ℝ) (hp : 1<p) (hR : 1≤R)
    (hRwin : R≤(n:ℝ)*quantitativeWindowRadius M)
    (ψ : ℝ→ℝ) (hψ : Continuous ψ) (hper : Function.Periodic ψ 1)
    (G L : ℝ) (hG : 0≤G) (hL : 0≤L) (hb : ∀x, |ψ x|≤G)
    (hlip : ∀x z, |ψ x-ψ z|≤L*|x-z|) :
    let B : ℝ := 2/Real.pi
    let A : ℝ := G*p*B^(p-1)*prefixMicroscopicError M n (quantitativeWindowGap M) R
    let D : ℝ := L*(R/(n:ℝ))*B^p
    |(n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|centeredSine n x-rateLimit x|^p)-actualRationalWeakLimit p ψ|≤
      (M:ℝ)^2*(A*(2*R)+(A+D)*(4*(logSinRateConst+2*p)^p+2/(p-1))+
        (2*G*B^p)*(2*R^(1-p)/(p-1)))+
      (n:ℝ)*G*(2/(Real.pi*quantitativeWindowRadius M*(n:ℝ)))^p+
      2*(G*p*actualLpUniformConst p*(3*actualLpUniformConst p)^(p-1))/(2*(M:ℝ)+1) := by
  let B := 2/Real.pi
  let A := G*p*B^(p-1)*prefixMicroscopicError M n (quantitativeWindowGap M) R
  let D := L*(R/(n:ℝ))*B^p
  let H := (M:ℝ)^2*(A*(2*R)+(A+D)*(4*(logSinRateConst+2*p)^p+2/(p-1))+
      (2*G*B^p)*(2*R^(1-p)/(p-1)))+(n:ℝ)*G*(2/(Real.pi*quantitativeWindowRadius M*(n:ℝ)))^p
  let J := (G*p*actualLpUniformConst p*(3*actualLpUniformConst p)^(p-1))/(2*(M:ℝ)+1)
  let F := (n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|centeredSine n x-rateLimit x|^p)
  let Q := (n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|centeredErrorPrefix n M x|^p)
  let U := actualRationalWeakLimit p ψ
  let V := finitePrefixCycleLimit M p ψ
  have h1 : |F-Q|≤J := by
    have h := actual_density_prefix_uniform_n n M hn p hp ψ hψ.measurable G hG hb
    simpa only [F,Q,J,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),unitLebesgue] using h
  have h2 : |Q-V|≤H := centeredErrorPrefix_cycle_rate M n hM hn hnM p R hp hR hRwin ψ hψ hper G L hG hL hb hlip
  have h3 : |V-U|≤J := by
    rw [abs_sub_comm]
    exact actual_limit_prefix_difference M p hp ψ hψ hper G hG hb
  change |F-U|≤_
  rw [show F-U=(F-Q)+(Q-V)+(V-U) by ring]
  calc
    _ ≤ |F-Q|+|Q-V|+|V-U| := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ J+H+J := add_le_add (add_le_add h1 h2) h3
    _ = _ := by dsimp [H,J];ring

#print axioms actual_limit_prefix_difference
#print axioms actual_general_p_discrepancy_cutoff
end SineSquareTail

set_option warningAsError true
noncomputable section
namespace SineSquareTail

/-- Elementary explicit algebra that turns five cutoff-term estimates into a
single error rate. Independent of graph / measure-theoretic imports. -/
theorem weakRate_combine_cutoff_terms (p M n R Q G L B S U K : ℝ)
    (hp : 1<p) (hM : 1≤M) (hn : 0<n) (hR : 1≤R) (hQ : 0≤Q)
    (hG : 0≤G) (hL : 0≤L) (hB : 0<B) (hS : 0≤S) (hU : 0≤U) (hK : 0≤K)
    (ht1 : M^4*R^3/n≤Q) (ht2 : M^2*R^(1-p)≤Q)
    (ht3 : M^(2*p)*n^(1-p)≤Q) (ht4 : M^2*R/n≤Q)
    (ht5 : 1/M≤2*Q) :
    let ε := B*(K*(M*R)^2/n+2*M/n)
    let A := G*p*B^(p-1)*ε
    let D := L*(R/n)*B^p
    let C := p*B^p*(K+2)
    M^2*(A*(2*R)+(A+D)*S+(2*G*B^p)*(2*R^(1-p)/(p-1)))+
      n*G*((8*B)*(M^2/n))^p+2*(G*p*U*(3*U)^(p-1))/(2*M+1) ≤
      (C*(2+S)+B^p*S+4*B^p/(p-1)+(8*B)^p+2*p*U*(3*U)^(p-1))*(G+L)*Q := by
  let ε := B*(K*(M*R)^2/n+2*M/n)
  let A := G*p*B^(p-1)*ε
  let D := L*(R/n)*B^p
  let C := p*B^p*(K+2)
  have hp0 : 0<p := by linarith
  have hM0 : 0<M := by linarith
  have hR0 : 0≤R := by linarith
  have hC : 0≤C := by dsimp [C];positivity
  have hMR : M≤M^2*R^2 := by
    calc
      _ ≤ M^2 := by simpa only [pow_two] using le_mul_of_one_le_right hM0.le hM
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by nlinarith [sq_nonneg (R-1)])
  have hε : ε≤B*(K+2)*(M^2*R^2/n) := by
    dsimp [ε]
    rw [mul_pow]
    calc
      _ ≤ B*(K*(M^2*R^2)/n+2*(M^2*R^2)/n) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMR (by norm_num)) hn.le)) hB.le
      _ = _ := by ring
  have hBpow : B^(p-1)*B=B^p := by
    calc
      _ = B^(p-1)*B^(1:ℝ) := by rw [Real.rpow_one]
      _ = B^((p-1)+1) := (Real.rpow_add hB _ _).symm
      _ = _ := by congr 1;ring
  have hA : A≤G*C*(M^2*R^2/n) := by
    have h := mul_le_mul_of_nonneg_left hε (show 0≤G*p*B^(p-1) by positivity)
    change G*p*B^(p-1)*ε≤_ at h
    unfold A C
    calc
      _ ≤ G*p*B^(p-1)*(B*(K+2)*(M^2*R^2/n)) := h
      _ = G*p*(B^(p-1)*B)*(K+2)*(M^2*R^2/n) := by ring
      _ = _ := by rw [hBpow];ring
  have hmain : M^2*A*(2*R+S) ≤ G*C*(2+S)*Q := by
    have hfac : 2*R+S≤(2+S)*R := by nlinarith [mul_nonneg hS (sub_nonneg.mpr hR)]
    calc
      _ ≤ M^2*(G*C*(M^2*R^2/n))*((2+S)*R) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hA (by positivity)) hfac (by positivity) (by positivity)
      _ = G*C*(2+S)*(M^4*R^3/n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht1 (by positivity)
  have htest : M^2*D*S ≤ L*B^p*S*Q := by
    calc
      _ = L*B^p*S*(M^2*R/n) := by dsimp [D];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht4 (by positivity)
  have htail : M^2*(2*G*B^p)*(2*R^(1-p)/(p-1)) ≤ G*(4*B^p/(p-1))*Q := by
    calc
      _ = G*(4*B^p/(p-1))*(M^2*R^(1-p)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht2 (by positivity)
  have hoff : n*G*((8*B)*(M^2/n))^p ≤ G*(8*B)^p*Q := by
    rw [Real.mul_rpow (by positivity) (by positivity),Real.div_rpow (by positivity) hn.le,
      show (M^2)^p=M^(2*p) by rw [← Real.rpow_natCast,← Real.rpow_mul hM0.le];norm_num,
      div_eq_mul_inv,← Real.rpow_neg hn.le]
    have hNpow : n*n^(-p)=n^(1-p) := by rw [Real.rpow_sub hn,Real.rpow_one,Real.rpow_neg hn.le,div_eq_mul_inv]
    calc
      _ = G*(8*B)^p*(M^(2*p)*(n*n^(-p))) := by ring
      _ = G*(8*B)^p*(M^(2*p)*n^(1-p)) := by rw [hNpow]
      _ ≤ _ := mul_le_mul_of_nonneg_left ht3 (by positivity)
  have htrunc : 2*(G*p*U*(3*U)^(p-1))/(2*M+1) ≤ G*(2*p*U*(3*U)^(p-1))*Q := by
    have hJ : 2/(2*M+1)≤1/M := (div_le_div_iff₀ (by positivity) hM0).2 (by linarith)
    calc
      _ = (G*p*U*(3*U)^(p-1))*(2/(2*M+1)) := by ring
      _ ≤ (G*p*U*(3*U)^(p-1))*(1/M) := mul_le_mul_of_nonneg_left hJ (by positivity)
      _ ≤ (G*p*U*(3*U)^(p-1))*(2*Q) := mul_le_mul_of_nonneg_left ht5 (by positivity)
      _ = _ := by ring
  change M^2*(A*(2*R)+(A+D)*S+(2*G*B^p)*(2*R^(1-p)/(p-1)))+
      n*G*((8*B)*(M^2/n))^p+2*(G*p*U*(3*U)^(p-1))/(2*M+1) ≤_
  calc
    _ = M^2*A*(2*R+S)+M^2*D*S+M^2*(2*G*B^p)*(2*R^(1-p)/(p-1))+
      n*G*((8*B)*(M^2/n))^p+2*(G*p*U*(3*U)^(p-1))/(2*M+1) := by ring
    _ ≤ G*C*(2+S)*Q+L*B^p*S*Q+G*(4*B^p/(p-1))*Q+G*(8*B)^p*Q+G*(2*p*U*(3*U)^(p-1))*Q :=
      add_le_add (add_le_add (add_le_add (add_le_add hmain htest) htail) hoff) htrunc
    _ ≤ (G+L)*C*(2+S)*Q+(G+L)*B^p*S*Q+(G+L)*(4*B^p/(p-1))*Q+
      (G+L)*(8*B)^p*Q+(G+L)*(2*p*U*(3*U)^(p-1))*Q := by
      have hGL : G≤G+L := by linarith
      have hLG : L≤G+L := by linarith
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGL hC) (by linarith : 0≤2+S)) hQ
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLG (Real.rpow_nonneg hB.le p)) hS) hQ
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGL (by positivity : 0≤4*B^p/(p-1))) hQ
      have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGL (Real.rpow_nonneg (by positivity : 0≤8*B) p)) hQ
      have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGL (by positivity : 0≤2*p*U*(3*U)^(p-1))) hQ
      exact add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5
    _ = _ := by ring

#print axioms weakRate_combine_cutoff_terms
end SineSquareTail

set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61AlmostEverywhere

def actualLipschitzWeakRateConst (p : ℝ) : ℝ :=
  let B : ℝ := 2/Real.pi
  let S := scalarTailMassConst p
  let U := actualLpUniformConst p
  let C := p*B^p*(kernelMicroscopicConst+2)
  C*(2+S)+B^p*S+4*B^p/(p-1)+(8*B)^p+2*p*U*(3*U)^(p-1)

/-- Explicit actual polynomial Lipschitz weak rate for every real p>1,
n≥32, and bounded real Lipschitz period-one test functions. -/
theorem actual_general_p_lipschitz_weak_rate (n : ℕ) (hn : 32≤n) (p : ℝ) (hp : 1<p)
    (ψ : ℝ→ℝ) (hψ : Continuous ψ) (hper : Function.Periodic ψ 1)
    (G L : ℝ) (hG : 0≤G) (hL : 0≤L) (hb : ∀x, |ψ x|≤G)
    (hlip : ∀x z, |ψ x-ψ z|≤L*|x-z|) :
    |(n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|centeredSine n x-rateLimit x|^p)-
      actualRationalWeakLimit p ψ|≤
      actualLipschitzWeakRateConst p*(G+L)*(n:ℝ)^(-weakRateBeta p) := by
  let M := weakRateModeCutoff n p
  let R := weakRateRadiusCutoff n p
  let β := weakRateBeta p
  let Q := (n:ℝ)^(-β)
  let B : ℝ := 2/Real.pi
  let S := scalarTailMassConst p
  let U := actualLpUniformConst p
  let K := kernelMicroscopicConst
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hQ : 0≤Q := Real.rpow_nonneg hn0.le _
  have hB : 0<B := by dsimp [B];positivity
  have hK : 0≤K := kernelMicroscopicConst_pos.le
  have hS : 0≤S := by
    dsimp [S,scalarTailMassConst]
    have h : 0≤logSinRateConst+2*p := by linarith [logSinRateConst_nonneg]
    positivity
  have hU : 0≤U := by
    dsimp [U,actualLpUniformConst]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg hS _)
  obtain ⟨hM,hnM,hR,hRwin,_,_⟩ := weakRate_cutoff_constraints n hn p hp
  obtain ⟨ht1,ht2,ht3,ht4,ht5⟩ := weakRate_cutoff_terms n hn p hp
  have hM0 : 0<(M:ℝ) := Nat.cast_pos.mpr hM
  have hM1 : (1:ℝ)≤M := by exact_mod_cast hM
  have hRwin' : R≤(n:ℝ)*quantitativeWindowRadius M := by
    dsimp [quantitativeWindowRadius]
    change R≤(n:ℝ)/(8*(M:ℝ)^2) at hRwin
    convert hRwin using 1
    ring
  have hcut := actual_general_p_discrepancy_cutoff M n hM (by omega) hnM p R hp hR hRwin'
    ψ hψ hper G L hG hL hb hlip
  have he : prefixMicroscopicError M n (quantitativeWindowGap M) R =
      B*(K*((M:ℝ)*R)^2/(n:ℝ)+2*(M:ℝ)/(n:ℝ)) := by
    dsimp [prefixMicroscopicError,quantitativeWindowGap,B,K]
    field_simp
  have hoff : 2/(Real.pi*quantitativeWindowRadius M*(n:ℝ)) =
      (8*B)*((M:ℝ)^2/(n:ℝ)) := by
    dsimp [quantitativeWindowRadius,B]
    field_simp
  dsimp only at hcut
  rw [he,hoff] at hcut
  have hcomb := weakRate_combine_cutoff_terms p (M:ℝ) (n:ℝ) R Q G L B S U K hp hM1 hn0 hR hQ
    hG hL hB hS hU hK ht1 ht2 ht3 ht4 ht5
  exact hcut.trans hcomb

#print axioms actual_general_p_lipschitz_weak_rate
end SineSquareTail
