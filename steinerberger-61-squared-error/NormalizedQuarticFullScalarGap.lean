/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticActualBLower
import NormalizedQuarticM1Lower
import NormalizedQuarticTailRational
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace NormalizedQuarticGap
open SineResonance SineSquareTail Stein61Rate

def actualM (q : ℕ) : ℝ := ∫ y,actualResProfile q y^4
def actualBtotal := denominatorAggregate actualB 2
def actualTtail := denominatorAggregate actualB 7
def actualOtail := denominatorAggregate actualM 2
def actualMtotal := actualM 1+actualOtail
def actualEcap := actualOtail/(2*actualMtotal)

theorem actualBtotal_bounds :
    Summable (fun k : ℕ=>(Nat.totient (k+2):ℝ)*actualB (k+2)) ∧
      0≤actualBtotal ∧ actualBtotal≤Bbar := by
  have h := denominator_Bbar actualB (fun q hq=>(actualB_upper q (by omega)).1)
    (fun q hq=>(actualB_upper q (by omega)).2)
  exact ⟨h.1,tsum_nonneg (fun k=>mul_nonneg (by positivity) (actualB_upper _ (by omega)).1),h.2⟩

theorem actualTtail_bounds :
    Summable (fun k : ℕ=>(Nat.totient (k+7):ℝ)*actualB (k+7)) ∧
      0≤actualTtail ∧ actualTtail≤Tbar := by
  have h := denominator_Tbar actualB (fun q hq=>(actualB_upper q (by omega)).1)
    (fun q hq=>(actualB_upper q (by omega)).2)
  exact ⟨h.1,tsum_nonneg (fun k=>mul_nonneg (by positivity) (actualB_upper _ (by omega)).1),h.2⟩

theorem actualM_nonneg (q : ℕ) : 0≤actualM q :=
  integral_nonneg (fun _=>by positivity)

theorem actualOtail_bounds :
    Summable (fun k : ℕ=>(Nat.totient (k+2):ℝ)*actualM (k+2)) ∧
      0≤actualOtail ∧ actualOtail≤Obar := by
  have h := denominator_Obar actualM (fun q _=> actualM_nonneg q)
    (fun q hq=>actualResProfile_L4_upper q (by omega))
  exact ⟨h.1,tsum_nonneg (fun k=>mul_nonneg (by positivity) (actualM_nonneg _)),h.2⟩

theorem actualMtotal_bounds : (3:ℝ)/8<actualMtotal ∧ actualMtotal≤Mbar := by
  have hO := actualOtail_bounds
  have h := actualResProfile_one_M1_lower
  have h' := actualResProfile_L4_upper 1 (by decide)
  have hW := W1_bounds
  have hpow : (qWeightMass 1)^4≤(100/157:ℝ)^4 :=
    pow_le_pow_left₀ (qWeightMass_pos 1 (by decide)).le hW.2.le _
  have hC := mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ)≤13/2)
  unfold actualMtotal Mbar
  norm_num at h'
  change (3:ℝ)/8<actualM 1 at h
  change actualM 1≤_ at h'
  exact ⟨by linarith [hO.2.1],by linarith [hO.2.2]⟩

theorem actualEcap_bounds : 0≤actualEcap ∧ actualEcap≤Ebar := by
  have hM := actualMtotal_bounds
  have hO := actualOtail_bounds
  unfold actualEcap Ebar
  constructor
  · exact div_nonneg hO.2.1 (by linarith)
  · apply (div_le_iff₀ (by linarith : 0<2*actualMtotal)).2
    have hO' := hO.2.1.trans hO.2.2
    nlinarith [mul_le_mul_of_nonneg_right hM.1.le hO']

/-- Actual full-component scalar comparison margin is positive, using
the maximum possible center displacement e≤O/(2M). This is not yet
the infinite-residue coefficient comparison: it is the exact scalar
bound to be inserted in that transport limit. -/
def actualFullScalarMargin : ℝ :=
  min (4*actualB 3/3) (2*actualB 2/3)-2*actualTtail-
    (2*actualBtotal+4*actualTtail)*actualEcap

theorem actualFullScalarMargin_positive : 0<actualFullScalarMargin := by
  have hB := actualBtotal_bounds
  have hT := actualTtail_bounds
  have he := actualEcap_bounds
  have h := gap_lower_of_bounds (actualB 2) (actualB 3) actualTtail actualBtotal actualEcap
    actualFullScalarMargin 0 (1/3) actualB_two_lower actualB_three_lower
    hT.2.1 hT.2.2 hB.2.1 hB.2.2 he.1 he.2
    (by unfold actualFullScalarMargin; rw [sub_zero])
  exact gap_weak.trans_le (by simpa only [sub_zero] using h)

#print axioms actualMtotal_bounds
#print axioms actualEcap_bounds
#print axioms actualFullScalarMargin_positive
end NormalizedQuarticGap
