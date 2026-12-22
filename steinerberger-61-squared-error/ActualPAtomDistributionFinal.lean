/- SPDX-License-Identifier: MIT -/
import ActualPAtomCutoffIdentity
import AtomThresholdPreparation
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Topology
namespace SineSquareTail
open SineGeneralP

theorem rationalDenPrefix_count_sharp_limit :
    Tendsto (fun N : ℕ => (Nat.card (RationalDenPrefix N):ℝ)/(N:ℝ)^2) atTop
      (𝓝 (3/Real.pi^2)) := by
  simp_rw [rationalDenPrefix_count_eq_totient]
  exact totientPrefix_sharp_limit

abbrev ActualAtomAbove (p X : ℝ) :=
  {r : RationalCyclePoint // atomThreshold p X<actualDenominatorMass p (r.1.den:ℝ)}

def actualAtomAboveCount (p X : ℝ) : ℕ := Nat.card (ActualAtomAbove p X)

theorem rationalDenPrefix_count_scaled_real (a : ℝ) (ha : 0<a) :
    Tendsto (fun X : ℝ => (Nat.card (RationalDenPrefix ⌊a*X⌋₊):ℝ)/X^2) atTop
      (𝓝 ((3/Real.pi^2)*a^2)) := by
  have hf : Tendsto (fun X : ℝ => ⌊a*X⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop ha)
  have h2 := (tendsto_nat_floor_mul_div_atTop ha.le).pow 2
  have hh := (rationalDenPrefix_count_sharp_limit.comp hf).mul h2
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop (1/a)] with X hX
  have hXa : 1≤a*X := by
    have h := (div_le_iff₀ ha).mp hX
    linarith
  have hX0 : 0<X := by
    have h := div_pos one_pos ha
    exact h.trans_le hX
  have hfloor : 1≤⌊a*X⌋₊ := (Nat.le_floor_iff (by linarith)).2 (by simpa using hXa)
  have hf0 : (⌊a*X⌋₊:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt (show 0<⌊a*X⌋₊ by omega))
  change ((Nat.card (RationalDenPrefix ⌊a*X⌋₊):ℝ)/(⌊a*X⌋₊:ℝ)^2)*
    ((⌊a*X⌋₊:ℝ)/X)^2 = _
  field_simp [hf0,hX0.ne']

/-- The exact label count above the mass threshold is eventually between
denominator prefix counts of radii aX and bX. -/
theorem actualAtomAboveCount_sandwich {p a b : ℝ} (hp : 1<p)
    (ha : 0<a) (ha1 : a<1) (hb : 1<b) :
    ∀ᶠ X : ℝ in atTop,
      Nat.card (RationalDenPrefix ⌊a*X⌋₊)≤actualAtomAboveCount p X ∧
      actualAtomAboveCount p X≤Nat.card (RationalDenPrefix ⌊b*X⌋₊) := by
  have hs := atomThreshold_denominator_sandwich hp ha ha1 hb
  have hb0 : 0<b := by linarith
  filter_upwards [eventually_gt_atTop (0:ℝ),hs] with X hX hS
  let f : ActualAtomAbove p X → RationalDenPrefix ⌊b*X⌋₊ :=
    fun r => ⟨r.1,(Nat.le_floor_iff (mul_nonneg hb0.le hX.le)).2
      ((hS r.1.1.den (Rat.den_pos r.1.1)).2 r.2)⟩
  have hf : Function.Injective f := by
    intro r s h
    apply Subtype.ext
    exact congrArg (fun z : RationalDenPrefix ⌊b*X⌋₊ => z.1) h
  let : Finite (RationalDenPrefix ⌊b*X⌋₊) := rationalDenPrefix_finite _
  let : Finite (ActualAtomAbove p X) := Finite.of_injective f hf
  let g : RationalDenPrefix ⌊a*X⌋₊ → ActualAtomAbove p X := fun r => ⟨r.1,
    (hS r.1.1.den (Rat.den_pos r.1.1)).1
      ((show (r.1.1.den:ℝ)≤(⌊a*X⌋₊:ℝ) by exact_mod_cast r.2).trans
        (Nat.floor_le (mul_nonneg ha.le hX.le)))⟩
  have hg : Function.Injective g := by
    intro r s h
    apply Subtype.ext
    exact congrArg (fun z : ActualAtomAbove p X => z.1) h
  exact ⟨Nat.card_le_card_of_injective g hg,Nat.card_le_card_of_injective f hf⟩

/-- Sharp number of rational atoms above mass κ_p/X^(2p+1). -/
theorem actualAtomAboveCount_sharp_limit {p : ℝ} (hp : 1<p) :
    Tendsto (fun X : ℝ => (actualAtomAboveCount p X:ℝ)/X^2) atTop (𝓝 (3/Real.pi^2)) := by
  let C := 3/Real.pi^2
  have hC : 0<C := by dsimp [C]; positivity
  change Tendsto _ atTop (𝓝 C)
  apply tendsto_order.2
  constructor
  · intro l hl
    let η := min (1/2:ℝ) ((C-l)/(4*C))
    have hη : 0<η := lt_min (by positivity) (div_pos (sub_pos.mpr hl) (by positivity))
    have hη1 : η≤1/2 := min_le_left _ _
    have hη2 : η≤(C-l)/(4*C) := min_le_right _ _
    let a := 1-η
    have ha : 0<a := by dsimp [a]; linarith
    have ha1 : a<1 := by dsimp [a]; linarith
    have hl' : l<C*a^2 := by
      have h := (le_div_iff₀ (by positivity : 0<4*C)).mp hη2
      have hsq : 0≤η^2 := sq_nonneg _
      dsimp [a]
      nlinarith [mul_nonneg hC.le hsq]
    have hlim := rationalDenPrefix_count_scaled_real a ha
    have hs := actualAtomAboveCount_sandwich hp ha ha1 (b:=2) (by norm_num)
    filter_upwards [(tendsto_order.1 hlim).1 l hl',hs] with X hX hS
    exact hX.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast hS.1) (sq_nonneg X))
  · intro u hu
    let η := min (1:ℝ) ((u-C)/(4*C))
    have hη : 0<η := lt_min (by positivity) (div_pos (sub_pos.mpr hu) (by positivity))
    have hη1 : η≤1 := min_le_left _ _
    have hη2 : η≤(u-C)/(4*C) := min_le_right _ _
    let b := 1+η
    have hb : 1<b := by dsimp [b]; linarith
    have hb0 : 0<b := by linarith
    have hu' : C*b^2<u := by
      have h := (le_div_iff₀ (by positivity : 0<4*C)).mp hη2
      have hsq : η^2≤η := by nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hη1)]
      dsimp [b]
      nlinarith [mul_le_mul_of_nonneg_left hsq hC.le]
    have hlim := rationalDenPrefix_count_scaled_real b hb0
    have hs := actualAtomAboveCount_sandwich hp (a:=1/2) (by norm_num) (by norm_num) hb
    filter_upwards [(tendsto_order.1 hlim).2 u hu',hs] with X hX hS
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hS.2) (sq_nonneg X)).trans_lt hX

#print axioms rationalDenPrefix_count_scaled_real
#print axioms actualAtomAboveCount_sandwich
#print axioms actualAtomAboveCount_sharp_limit
end SineSquareTail

namespace SineSquareTail
open SineGeneralP

def smallAtomWeight (p X : ℝ) (r : RationalCyclePoint) : ℝ :=
  if actualDenominatorMass p (r.1.den:ℝ)≤atomThreshold p X then
    actualDenominatorMass p (r.1.den:ℝ) else 0

def smallAtomMass (p X : ℝ) : ℝ := ∑' r : RationalCyclePoint,smallAtomWeight p X r

theorem smallAtomWeight_summable {p : ℝ} (hp : 1<p) (X : ℝ) :
    Summable (smallAtomWeight p X) := by
  have h := rationalCycleTailWeight_summable hp 0
  apply h.of_nonneg_of_le
  · intro r
    unfold smallAtomWeight
    split_ifs
    · exact powerMass_nonneg _ _
    · norm_num
  · intro r
    unfold smallAtomWeight rationalCycleTailWeight
    rw [if_pos (Rat.den_pos r.1)]
    split_ifs
    · exact le_rfl
    · exact powerMass_nonneg _ _

theorem smallAtomMass_sandwich {p a b : ℝ} (hp : 1<p)
    (ha : 0<a) (ha1 : a<1) (hb : 1<b) :
    ∀ᶠ X : ℝ in atTop,
      (∑' r : RationalCyclePoint,rationalCycleTailWeight p ⌊b*X⌋₊ r) ≤ smallAtomMass p X ∧
      smallAtomMass p X ≤ ∑' r : RationalCyclePoint,rationalCycleTailWeight p ⌊a*X⌋₊ r := by
  have hs := atomThreshold_denominator_sandwich hp ha ha1 hb
  have hb0 : 0<b := by linarith
  filter_upwards [eventually_gt_atTop (0:ℝ),hs] with X hX hS
  constructor
  · unfold smallAtomMass
    apply (rationalCycleTailWeight_summable hp _).tsum_le_tsum _ (smallAtomWeight_summable hp X)
    intro r
    unfold rationalCycleTailWeight smallAtomWeight
    by_cases hd : ⌊b*X⌋₊<r.1.den
    · rw [if_pos hd]
      have hn : ¬(r.1.den:ℝ)≤b*X := by
        intro h
        exact (not_le_of_gt hd) ((Nat.le_floor_iff (mul_nonneg hb0.le hX.le)).2 h)
      have hh := not_lt.mp (mt (hS r.1.den (Rat.den_pos r.1)).2 hn)
      rw [if_pos hh]
    · rw [if_neg hd]
      split_ifs
      · exact powerMass_nonneg _ _
      · rfl
  · unfold smallAtomMass
    apply (smallAtomWeight_summable hp X).tsum_le_tsum _ (rationalCycleTailWeight_summable hp _)
    intro r
    unfold smallAtomWeight rationalCycleTailWeight
    by_cases hm : actualDenominatorMass p (r.1.den:ℝ)≤atomThreshold p X
    · rw [if_pos hm]
      have hn : ¬(r.1.den:ℝ)≤a*X := mt (hS r.1.den (Rat.den_pos r.1)).1 (not_lt_of_ge hm)
      have hd : ⌊a*X⌋₊<r.1.den := by
        by_contra! h
        exact hn ((show (r.1.den:ℝ)≤(⌊a*X⌋₊:ℝ) by exact_mod_cast h).trans
          (Nat.floor_le (mul_nonneg ha.le hX.le)))
      rw [if_pos hd]
    · rw [if_neg hm]
      split_ifs
      · exact powerMass_nonneg _ _
      · rfl

theorem rationalCycleTail_floor_scaled_limit {p a : ℝ} (hp : 1<p) (ha : 0<a) :
    Tendsto (fun X : ℝ => X^(2*p-1)*∑' r : RationalCyclePoint,
      rationalCycleTailWeight p ⌊a*X⌋₊ r) atTop
      (𝓝 ((actualLimitingMass p*6/(Real.pi^2*(2*p-1)))*a^(-(2*p-1)))) := by
  let s := 2*p-1
  have hs : 0<s := by dsimp [s]; linarith
  have hf : Tendsto (fun X : ℝ => ⌊a*X⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop ha)
  have h1 := (rationalCycleTail_sharp_limit hp).comp hf
  have h2 := (Real.continuousAt_rpow_const a (-s) (Or.inl ha.ne')).tendsto.comp
    (tendsto_nat_floor_mul_div_atTop ha.le)
  have hh := h1.mul h2
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop (1/a)] with X hX
  have hXa : 1≤a*X := by
    have h := (div_le_iff₀ ha).mp hX
    linarith
  have hX0 : 0<X := (div_pos one_pos ha).trans_le hX
  have hfloor : 1≤⌊a*X⌋₊ := (Nat.le_floor_iff (by linarith)).2 (by simpa using hXa)
  have hfloor0 : 0<(⌊a*X⌋₊:ℝ) := by exact_mod_cast (show 0<⌊a*X⌋₊ by omega)
  change ((⌊a*X⌋₊:ℝ)^s*(∑' r : RationalCyclePoint,rationalCycleTailWeight p ⌊a*X⌋₊ r))*
    ((⌊a*X⌋₊:ℝ)/X)^(-s) = _
  rw [Real.div_rpow hfloor0.le hX0.le,Real.rpow_neg hfloor0.le,Real.rpow_neg hX0.le]
  change _ = X^s*_
  field_simp [(Real.rpow_pos_of_pos hfloor0 s).ne',(Real.rpow_pos_of_pos hX0 s).ne']

/-- Sharp total mass of the small atoms of mass at most κ_p/X^(2p+1). -/
theorem smallAtomMass_sharp_limit {p : ℝ} (hp : 1<p) :
    Tendsto (fun X : ℝ => X^(2*p-1)*smallAtomMass p X) atTop
      (𝓝 (actualLimitingMass p*6/(Real.pi^2*(2*p-1)))) := by
  let C := actualLimitingMass p*6/(Real.pi^2*(2*p-1))
  let s := 2*p-1
  have hs : 0<s := by dsimp [s]; linarith
  have hκ := actual_limiting_mass_pos hp
  have hC : 0<C := by
    dsimp [C]
    exact div_pos (mul_pos hκ (by norm_num)) (mul_pos (sq_pos_of_pos Real.pi_pos) hs)
  change Tendsto _ atTop (𝓝 C)
  apply tendsto_order.2
  constructor
  · intro l hl
    obtain ⟨b,hb,hbL⟩ : ∃ b : ℝ, 1<b ∧ l<C*b^(-s) := by
      by_cases hl0 : l≤0
      · exact ⟨2,by norm_num,hl0.trans_lt (mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _))⟩
      · let t := (l+C)/2
        have ht0 : 0<t := by dsimp [t]; linarith
        have htC : t<C := by dsimp [t]; linarith
        let b := (C/t)^(1/s)
        have hb : 1<b := Real.one_lt_rpow ((lt_div_iff₀ ht0).2 (by simpa using htC)) (by positivity)
        have he : C*b^(-s)=t := by
          unfold b
          rw [← Real.rpow_mul (div_nonneg hC.le ht0.le),show 1/s*(-s)=(-1:ℝ) by field_simp,Real.rpow_neg_one]
          field_simp [hC.ne',ht0.ne']
        exact ⟨b,hb,by rw [he]; dsimp [t]; linarith⟩
    have hlim := rationalCycleTail_floor_scaled_limit hp (a:=b) (by linarith)
    have hS := smallAtomMass_sandwich hp (a:=1/2) (by norm_num) (by norm_num) hb
    filter_upwards [(tendsto_order.1 hlim).1 l hbL,hS,eventually_gt_atTop (0:ℝ)] with X hX hS hx
    exact hX.trans_le (mul_le_mul_of_nonneg_left hS.1 (Real.rpow_nonneg hx.le _))
  · intro u hu
    let t := (u+C)/2
    have ht0 : 0<t := by dsimp [t]; linarith
    have htC : C<t := by dsimp [t]; linarith
    let a := (C/t)^(1/s)
    have ha : 0<a := Real.rpow_pos_of_pos (div_pos hC ht0) _
    have ha1 : a<1 := Real.rpow_lt_one (div_pos hC ht0).le ((div_lt_one ht0).2 htC) (by positivity)
    have he : C*a^(-s)=t := by
      unfold a
      rw [← Real.rpow_mul (div_nonneg hC.le ht0.le),show 1/s*(-s)=(-1:ℝ) by field_simp,Real.rpow_neg_one]
      field_simp [hC.ne',ht0.ne']
    have hu' : C*a^(-s)<u := by rw [he]; dsimp [t]; linarith
    have hlim := rationalCycleTail_floor_scaled_limit hp ha
    have hS := smallAtomMass_sandwich hp ha ha1 (b:=2) (by norm_num)
    filter_upwards [(tendsto_order.1 hlim).2 u hu',hS,eventually_gt_atTop (0:ℝ)] with X hX hS hx
    exact (mul_le_mul_of_nonneg_left hS.2 (Real.rpow_nonneg hx.le _)).trans_lt hX

#print axioms smallAtomMass_sandwich
#print axioms smallAtomMass_sharp_limit
end SineSquareTail
