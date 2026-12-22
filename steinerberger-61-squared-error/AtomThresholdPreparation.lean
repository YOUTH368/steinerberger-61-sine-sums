/- SPDX-License-Identifier: MIT -/
import TotientSummatory
import Mathlib.Analysis.Normed.Group.Tannery
import AtomMassMonotone
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory
open scoped Topology
namespace SineGeneralP

def normalizedFloorRatio (N d : ℕ) : ℝ := ((N/d:ℕ):ℝ)/(N:ℝ)

theorem normalizedFloorRatio_bounds {N d : ℕ} (hN : 0<N) (hd : 0<d) :
    0≤normalizedFloorRatio N d ∧ normalizedFloorRatio N d≤1/(d:ℝ) ∧
      1/(d:ℝ)-1/(N:ℝ)≤normalizedFloorRatio N d := by
  have hN0 : 0<(N:ℝ) := by exact_mod_cast hN
  have hd0 : 0<(d:ℝ) := by exact_mod_cast hd
  have h := nat_div_cast_bounds N d hd
  unfold normalizedFloorRatio
  refine ⟨by positivity,?_,?_⟩
  · apply (div_le_iff₀ hN0).2
    calc
      _ ≤ (N:ℝ)/(d:ℝ) := h.1
      _ = _ := by ring
  · apply (le_div_iff₀ hN0).2
    have he : (1/(d:ℝ)-1/(N:ℝ))*(N:ℝ)=(N:ℝ)/(d:ℝ)-1 := by field_simp [hN0.ne',hd0.ne']
    rw [he]
    linarith [h.2]

theorem normalizedFloorRatio_tendsto (d : ℕ) (hd : 0<d) :
    Tendsto (fun N : ℕ => normalizedFloorRatio N d) atTop (𝓝 (1/(d:ℝ))) := by
  have hbound : ∀ᶠ N : ℕ in atTop, ‖normalizedFloorRatio N d-1/(d:ℝ)‖≤1/(N:ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have h := normalizedFloorRatio_bounds hN hd
    rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr h.2.1)]
    linarith [h.2.2]
  have ht : Tendsto (fun N : ℕ => (1:ℝ)/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hzero := squeeze_zero_norm' hbound ht
  have he : (fun N : ℕ => 1/(d:ℝ)+(normalizedFloorRatio N d-1/(d:ℝ))) =
      (fun N => normalizedFloorRatio N d) := by funext N; ring
  simpa only [he,add_zero] using hzero.const_add (1/(d:ℝ))

def normalizedMoebiusPrefixTerm (N d : ℕ) : ℝ :=
  realMoebius d*(normalizedFloorRatio N d)*((((N/d:ℕ):ℝ)+1)/(N:ℝ))/2

theorem normalizedMoebiusPrefixTerm_domination {N : ℕ} (hN : 0<N) (d : ℕ) :
    ‖normalizedMoebiusPrefixTerm N d‖≤(d:ℝ)^(-2:ℝ) := by
  by_cases hd : d=0
  · subst d
    simp [normalizedMoebiusPrefixTerm,normalizedFloorRatio,realMoebius]
  · have hdN := Nat.pos_of_ne_zero hd
    have hd0 : 0<(d:ℝ) := by exact_mod_cast hdN
    have hN0 : 0<(N:ℝ) := by exact_mod_cast hN
    by_cases hdn : d≤N
    · have hdnR : (d:ℝ)≤N := by exact_mod_cast hdn
      have h := normalizedFloorRatio_bounds hN hdN
      have hb : 0≤(((N/d:ℕ):ℝ)+1)/(N:ℝ) := by positivity
      have hb' : (((N/d:ℕ):ℝ)+1)/(N:ℝ)≤2/(d:ℝ) := by
        have he : (((N/d:ℕ):ℝ)+1)/(N:ℝ)=normalizedFloorRatio N d+1/(N:ℝ) := by
          unfold normalizedFloorRatio
          ring
        rw [he]
        have hInv := one_div_le_one_div_of_le hd0 hdnR
        calc
          _ ≤ 1/(d:ℝ)+1/(d:ℝ) := add_le_add h.2.1 hInv
          _ = _ := by ring
      unfold normalizedMoebiusPrefixTerm
      rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_mul,abs_mul,
        abs_of_nonneg h.1,abs_of_nonneg hb]
      calc
        _ ≤ 1*(1/(d:ℝ))*(2/(d:ℝ))/2 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact mul_le_mul (mul_le_mul (realMoebius_abs_le_one d) h.2.1 h.1 (by norm_num)) hb'
            hb (by positivity)
        _ = _ := by rw [Real.rpow_neg hd0.le,Real.rpow_two]; field_simp [hd0.ne']
    · have hz : N/d=0 := Nat.div_eq_of_lt (lt_of_not_ge hdn)
      simp only [normalizedMoebiusPrefixTerm,normalizedFloorRatio,hz,Nat.cast_zero,zero_div,
        mul_zero,zero_mul,norm_zero]
      exact Real.rpow_nonneg hd0.le _

theorem normalizedMoebiusPrefixTerm_tendsto (d : ℕ) :
    Tendsto (fun N : ℕ => normalizedMoebiusPrefixTerm N d) atTop
      (𝓝 (moebiusPower 2 d/2)) := by
  by_cases hd : d=0
  · subst d
    simp [normalizedMoebiusPrefixTerm,normalizedFloorRatio,realMoebius,moebiusPower]
  · have h := normalizedFloorRatio_tendsto d (Nat.pos_of_ne_zero hd)
    have hi : Tendsto (fun N : ℕ => (1:ℝ)/(N:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hB := h.add hi
    have hBe (N : ℕ) : normalizedFloorRatio N d+1/(N:ℝ)=(((N/d:ℕ):ℝ)+1)/(N:ℝ) := by
      unfold normalizedFloorRatio; ring
    simp_rw [hBe] at hB
    rw [add_zero] at hB
    have hlim := ((h.const_mul (realMoebius d)).mul hB).div_const 2
    have he : realMoebius d*(1/(d:ℝ))*(1/(d:ℝ))/2=moebiusPower 2 d/2 := by
      unfold moebiusPower
      rw [Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_two]
      field_simp [show (d:ℝ)≠0 by exact_mod_cast hd]
    rw [he] at hlim
    exact hlim

theorem totientPrefix_normalized_eq_tsum (N : ℕ) :
    totientPrefix N/(N:ℝ)^2 = ∑' d : ℕ,normalizedMoebiusPrefixTerm N d := by
  rw [totientPrefix_convolution]
  simp_rw [div_eq_mul_inv]
  rw [← tsum_mul_right]
  apply tsum_congr
  intro d
  unfold normalizedMoebiusPrefixTerm normalizedFloorRatio
  by_cases hN : N=0
  · subst N
    simp
  · have hN0 : (N:ℝ)≠0 := by exact_mod_cast hN
    field_simp [hN0]

/-- Classical sharp summatory totient asymptotic, proved directly by
Möbius convolution and dominated convergence. -/
theorem totientPrefix_sharp_limit :
    Tendsto (fun N : ℕ => totientPrefix N/(N:ℝ)^2) atTop
      (𝓝 (3/Real.pi^2)) := by
  have hs : Summable (fun d : ℕ => (d:ℝ)^(-2:ℝ)) :=
    (Real.summable_nat_rpow (p := -2)).mpr (by norm_num)
  have hb : ∀ᶠ N : ℕ in atTop,∀ d, ‖normalizedMoebiusPrefixTerm N d‖≤(d:ℝ)^(-2:ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with N hN d
    exact normalizedMoebiusPrefixTerm_domination hN d
  have h := tendsto_tsum_of_dominated_convergence hs normalizedMoebiusPrefixTerm_tendsto hb
  have hright : (∑' d : ℕ,moebiusPower 2 d/2)=3/Real.pi^2 := by
    simp_rw [div_eq_mul_inv]
    rw [tsum_mul_right,moebiusPower_two_tsum]
    field_simp [Real.pi_ne_zero]
    norm_num
  simp_rw [← totientPrefix_normalized_eq_tsum,hright] at h
  exact h

#print axioms normalizedFloorRatio_tendsto
#print axioms normalizedMoebiusPrefixTerm_domination
#print axioms totientPrefix_sharp_limit
end SineGeneralP

namespace SineGeneralP
open SineSquareTail

def atomThreshold (p X : ℝ) : ℝ := actualLimitingMass p/X^(2*p+1)

/-- Individual atom mass has the strict denominator power asymptotic. -/
theorem actualScaledDenominatorMass_tendsto {p : ℝ} (hp : 1<p) :
    Tendsto (fun q : ℕ => (q:ℝ)^(2*p+1)*actualDenominatorMass p (q:ℝ)) atTop
      (𝓝 (actualLimitingMass p)) := by
  let κ := actualLimitingMass p
  let C := actualDenominatorErrorConst p hp
  let F (q : ℕ) := (q:ℝ)^(2*p+1)*actualDenominatorMass p (q:ℝ)
  have hbound : ∀ᶠ q : ℕ in atTop, ‖F q-κ‖≤C/(q:ℝ)^2 := by
    filter_upwards [eventually_gt_atTop 0] with q hq
    have hq1 : 1≤(q:ℝ) := by exact_mod_cast hq
    rw [Real.norm_eq_abs]
    exact scaledAtomMass_abs_error hp hq1
  have hzero : Tendsto (fun q : ℕ => C/(q:ℝ)^2) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (y:=2) (by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul C
    rw [mul_zero] at h
    refine h.congr (fun q => ?_)
    change C*(q:ℝ)^(-2:ℝ)=C/(q:ℝ)^2
    rw [Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_two,div_eq_mul_inv]
  have h := squeeze_zero_norm' hbound hzero
  have he : (fun q : ℕ => κ+(F q-κ))=F := by funext q; ring
  simpa only [he,add_zero] using h.const_add κ

theorem atomThreshold_tendsto_zero {p : ℝ} (hp : 1<p) :
    Tendsto (atomThreshold p) atTop (𝓝 0) := by
  unfold atomThreshold
  exact tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by linarith))

/-- Eventual uniform inclusion of denominator cutoffs on both sides of the
actual individual-mass threshold. Strictness uses every finite denominator
mass being positive, not a monotonicity assumption on B_p(q). -/
theorem atomThreshold_denominator_sandwich {p a b : ℝ} (hp : 1<p)
    (ha : 0<a) (ha1 : a<1) (hb : 1<b) :
    ∀ᶠ X : ℝ in atTop,∀ q : ℕ,0<q →
      (((q:ℝ)≤a*X) → atomThreshold p X<actualDenominatorMass p (q:ℝ)) ∧
      ((atomThreshold p X<actualDenominatorMass p (q:ℝ)) → (q:ℝ)≤b*X) := by
  let r := 2*p+1
  let κ := actualLimitingMass p
  have hr : 0<r := by dsimp [r]; linarith
  have hκ : 0<κ := actual_limiting_mass_pos hp
  have hb0 : 0<b := by linarith
  have hA : 0<a^r := Real.rpow_pos_of_pos ha _
  have hB : 0<b^r := Real.rpow_pos_of_pos hb0 _
  have haPow : a^r<1 := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow ha.le ha1 hr
  have hbPow : 1<b^r := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow (by norm_num : (0:ℝ)≤1) hb hr
  have hlow : κ*a^r<κ := by simpa using mul_lt_mul_of_pos_left haPow hκ
  have hhigh : κ<κ*b^r := by simpa using mul_lt_mul_of_pos_left hbPow hκ
  have hlim := actualScaledDenominatorMass_tendsto hp
  have he : ∀ᶠ q : ℕ in atTop,κ*a^r<(q:ℝ)^r*actualDenominatorMass p (q:ℝ) ∧
      (q:ℝ)^r*actualDenominatorMass p (q:ℝ)<κ*b^r :=
    ((tendsto_order.1 hlim).1 _ hlow).and ((tendsto_order.1 hlim).2 _ hhigh)
  obtain ⟨q0,hq0⟩ := eventually_atTop.1 he
  have hsmall : ∀ᶠ X : ℝ in atTop,∀ q ∈ Finset.range q0,0<q →
      atomThreshold p X<actualDenominatorMass p (q:ℝ) := by
    rw [eventually_all_finset]
    intro q _
    by_cases hq : 0<q
    · have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
      filter_upwards [(tendsto_order.1 (atomThreshold_tendsto_zero hp)).2 _
        (actual_denominator_mass_pos hp hq1)] with X hX _
      exact hX
    · exact Eventually.of_forall fun X h => False.elim (hq h)
  have hXlarge : ∀ᶠ X : ℝ in atTop, (q0:ℝ)/b≤X := eventually_ge_atTop _
  filter_upwards [eventually_gt_atTop (0:ℝ),hsmall,hXlarge] with X hX hS hXL q hq
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hBq : 0<actualDenominatorMass p (q:ℝ) := actual_denominator_mass_pos hp hq1
  have hXpow : 0<X^r := Real.rpow_pos_of_pos hX _
  by_cases hqsmall : q<q0
  · refine ⟨fun _ => hS q (Finset.mem_range.mpr hqsmall) hq,fun _ => ?_⟩
    have h := (div_le_iff₀ hb0).mp hXL
    have hqR0 : (q:ℝ)≤q0 := by exact_mod_cast hqsmall.le
    linarith
  · have hqbig := hq0 q (le_of_not_gt hqsmall)
    constructor
    · intro hqx
      change κ/X^r<actualDenominatorMass p (q:ℝ)
      apply (div_lt_iff₀ hXpow).2
      have hpow : (q:ℝ)^r≤a^r*X^r := by
        rw [← Real.mul_rpow ha.le hX.le]
        exact Real.rpow_le_rpow hqR.le hqx hr.le
      have h := (hqbig.1.trans_le (mul_le_mul_of_nonneg_right hpow hBq.le))
      have hh : κ*a^r<(actualDenominatorMass p (q:ℝ)*X^r)*a^r := by
        calc
          _ < (a^r*X^r)*actualDenominatorMass p (q:ℝ) := h
          _ = _ := by ring
      exact (mul_lt_mul_iff_left₀ hA).mp hh
    · intro hatom
      by_contra! hqx
      change κ/X^r<actualDenominatorMass p (q:ℝ) at hatom
      have h := (div_lt_iff₀ hXpow).mp hatom
      have hpow : b^r*X^r≤(q:ℝ)^r := by
        rw [← Real.mul_rpow hb0.le hX.le]
        exact Real.rpow_le_rpow (mul_nonneg hb0.le hX.le) hqx.le hr.le
      have hh := (mul_lt_mul_of_pos_left h hB).trans_le
        (show b^r*(actualDenominatorMass p (q:ℝ)*X^r)≤(q:ℝ)^r*actualDenominatorMass p (q:ℝ) by
          calc
            _ = (b^r*X^r)*actualDenominatorMass p (q:ℝ) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hpow hBq.le)
      have hbad : κ*b^r<(q:ℝ)^r*actualDenominatorMass p (q:ℝ) := by
        calc
          _ = b^r*κ := by ring
          _ < _ := hh
      exact (not_lt_of_ge hqbig.2.le) hbad

#print axioms actualScaledDenominatorMass_tendsto
#print axioms atomThreshold_denominator_sandwich
end SineGeneralP
