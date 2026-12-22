/- SPDX-License-Identifier: MIT -/
import ActualPSharpTail
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
set_option warningAsError true
noncomputable section
open Filter Topology
open scoped Topology
namespace SineGeneralP
open SineSquareTail

def scaledAtomMass (p q : ℝ) : ℝ := q^(2*p+1)*actualDenominatorMass p q

theorem scaledAtomMass_abs_error {p q : ℝ} (hp : 1<p) (hq : 1≤q) :
    |scaledAtomMass p q-actualLimitingMass p|≤actualDenominatorErrorConst p hp/q^2 := by
  have hq0 : 0<q := by linarith
  have h := actual_denominator_mass_error hp hq
  let M := actualDenominatorErrorConst p hp
  change |actualDenominatorMass p q-actualLimitingMass p/q^(2*p+1)|≤M/q^(2*p+3) at h
  have hpow : 0<q^(2*p+1) := Real.rpow_pos_of_pos hq0 _
  have h' := mul_le_mul_of_nonneg_left h hpow.le
  have he : q^(2*p+1)*(actualDenominatorMass p q-actualLimitingMass p/q^(2*p+1))=
      scaledAtomMass p q-actualLimitingMass p := by
    unfold scaledAtomMass; field_simp [hpow.ne']
  have he' : q^(2*p+3)=q^(2*p+1)*q^2 := by
    rw [show 2*p+3=2*p+1+2 by ring,Real.rpow_add hq0,Real.rpow_two]
  rw [← he,abs_mul,abs_of_nonneg hpow.le]
  calc
    _ ≤ q^(2*p+1)*(M/q^(2*p+3)) := h'
    _ = _ := by rw [he']; field_simp [hpow.ne',hq0.ne']; rfl

/-- Strict decrease of atom masses once the explicit two-term asymptotic
error is smaller than the consecutive leading power gap. -/
theorem actualDenominatorMass_succ_lt_of_margin {p q : ℝ} (hp : 1<p) (hq : 1≤q)
    (hhalf : actualDenominatorErrorConst p hp/q^2 ≤ actualLimitingMass p/2)
    (hmarg : 4*actualDenominatorErrorConst p hp <
      actualLimitingMass p*(2*p+1)*q) :
    actualDenominatorMass p (q+1)<actualDenominatorMass p q := by
  let r := 2*p+1
  let κ := actualLimitingMass p
  let M := actualDenominatorErrorConst p hp
  let A := scaledAtomMass p
  have hr : 1≤r := by dsimp [r]; linarith
  have hr0 : 0<r := by linarith
  have hκ : 0<κ := actual_limiting_mass_pos hp
  have hq0 : 0<q := by linarith
  have hq1 : 0<q+1 := by positivity
  have h := abs_le.mp (scaledAtomMass_abs_error hp hq)
  have hnext := abs_le.mp (scaledAtomMass_abs_error hp (q:=q+1) (by linarith))
  change -(M/q^2)≤A q-κ ∧ A q-κ≤M/q^2 at h
  change -(M/(q+1)^2)≤A (q+1)-κ ∧ A (q+1)-κ≤M/(q+1)^2 at hnext
  change M/q^2 ≤ κ/2 at hhalf
  change 4*M < κ*r*q at hmarg
  have hA : κ-M/q^2≤A q := by linarith [h.1]
  have hAhalf : κ/2≤A q := by linarith
  have hMdiv : 0≤M/q^2 := by linarith [h.1,h.2]
  have hM : 0≤M := by simpa using (le_div_iff₀ (sq_pos_of_pos hq0)).mp hMdiv
  have hnext' : A (q+1)≤κ+M/q^2 := by
    have hdiv : M/(q+1)^2≤M/q^2 :=
      div_le_div_of_nonneg_left hM (sq_pos_of_pos hq0) (by nlinarith)
    linarith [hnext.2,hdiv]
  have hgap : 2*M/q^2 < κ*r/(2*q) := by
    apply (div_lt_div_iff₀ (sq_pos_of_pos hq0) (by positivity)).2
    nlinarith [mul_lt_mul_of_pos_right hmarg hq0]
  have hBern : 1+r/q≤(1+1/q)^r := by
    have h := one_add_mul_self_le_rpow_one_add (s:=1/q) (by linarith [show 0≤1/q by positivity] : -1≤1/q) hr
    convert h using 1 ; ring
  have hA0 : 0≤A q := by linarith
  have hGrow : A (q+1)<A q*(1+1/q)^r := by
    calc
      _ ≤ κ+M/q^2 := hnext'
      _ < (κ-M/q^2)+κ*r/(2*q) := by
        have heGap : 2*M/q^2=2*(M/q^2) := by ring
        rw [heGap] at hgap
        linarith [hgap]
      _ ≤ A q + A q*(r/q) := by
        apply add_le_add hA
        have hfactor : 0≤r/q := div_nonneg hr0.le hq0.le
        have hh := mul_le_mul_of_nonneg_right hAhalf hfactor
        convert hh using 1 ; ring
      _ = A q*(1+r/q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hBern hA0
  have he : A q*(1+1/q)^r = actualDenominatorMass p q*(q+1)^r := by
    unfold A scaledAtomMass
    change q^r*actualDenominatorMass p q*(1+1/q)^r = _
    rw [show q^r*actualDenominatorMass p q*(1+1/q)^r =
      actualDenominatorMass p q*(q^r*(1+1/q)^r) by ring,
      ← Real.mul_rpow hq0.le (by positivity),show q*(1+1/q)=q+1 by field_simp [hq0.ne']]
  rw [he] at hGrow
  change (q+1)^r*actualDenominatorMass p (q+1)<actualDenominatorMass p q*(q+1)^r at hGrow
  rw [mul_comm ((q+1)^r)] at hGrow
  exact (mul_lt_mul_iff_left₀ (Real.rpow_pos_of_pos hq1 r)).mp hGrow

theorem actualDenominatorMass_eventually_decreasing {p : ℝ} (hp : 1<p) :
    ∀ᶠ q : ℝ in atTop,actualDenominatorMass p (q+1)<actualDenominatorMass p q := by
  let κ := actualLimitingMass p
  let M := actualDenominatorErrorConst p hp
  let r := 2*p+1
  have hκ : 0<κ := actual_limiting_mass_pos hp
  have hr : 0<r := by dsimp [r]; linarith
  have hzero : Tendsto (fun q : ℝ => M/q^2) atTop (𝓝 0) := by
    have h : Tendsto (fun q : ℝ => M/q^(2:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (y:=2) (by norm_num))
    simpa only [Real.rpow_two] using h
  have hhalf := (tendsto_order.1 hzero).2 (κ/2) (by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ),hhalf,eventually_gt_atTop (4*M/(κ*r))] with q hq hh hqM
  exact actualDenominatorMass_succ_lt_of_margin hp hq hh.le ((div_lt_iff₀ (mul_pos hκ hr)).mp hqM |>.trans_eq (by ring))

#print axioms actualDenominatorMass_succ_lt_of_margin
#print axioms actualDenominatorMass_eventually_decreasing
end SineGeneralP
