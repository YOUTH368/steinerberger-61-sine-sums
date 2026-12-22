/- SPDX-License-Identifier: MIT -/
import ActualPSharpTail
import GeneralLpRatCount
set_option warningAsError true
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal Topology
namespace SineSquareTail
open SineGeneralP

abbrev rationalDenFiber (q : ℕ) := {r : RationalCyclePoint // r.1.den=q}

def rationalDenNumerators (q : ℕ) : Finset ℕ :=
  (Finset.Ico 1 (1+q)).filter (fun a => q.Coprime a)

/-- Reduced rational circle labels with denominator q are precisely the
coprime positive numerators in [1,q], including 1/1. -/
def rationalDenFiberEquiv (q : ℕ) : rationalDenFiber q ≃ ↥(rationalDenNumerators q) where
  toFun r := ⟨r.1.1.num.natAbs,by
    have hp : 0<r.1.1.num := Rat.num_pos.mpr r.1.2.1
    have hnpos : 0<r.1.1.num.natAbs := Int.natAbs_pos.mpr hp.ne'
    have hnle := rational_cycle_num_le_den r.1
    rw [r.2] at hnle
    have hc := r.1.1.reduced.symm
    rw [r.2] at hc
    simp only [rationalDenNumerators,Finset.mem_filter,Finset.mem_Ico]
    exact ⟨⟨by omega,by omega⟩,hc⟩⟩
  invFun a := by
    have ha := a.property
    simp only [rationalDenNumerators,Finset.mem_filter,Finset.mem_Ico] at ha
    have hq : 0<q := by omega
    let r : ℚ := Rat.mk' (a.1:ℤ) q hq.ne' (by simpa using ha.2.symm)
    have hnum : r.num=(a.1:ℤ) := rfl
    have hden : r.den=q := rfl
    have hqR : (0:ℚ)<(q:ℚ) := by exact_mod_cast hq
    have ha0 : (0:ℚ)<(a.1:ℚ) := by exact_mod_cast (show 0<a.1 by omega)
    have hale : (a.1:ℚ)≤(q:ℚ) := by exact_mod_cast (show a.1≤q by omega)
    refine ⟨⟨r,?_⟩,hden⟩
    rw [← Rat.num_div_den r,hnum,hden,Int.cast_natCast]
    exact ⟨div_pos ha0 hqR,(div_le_one hqR).2 hale⟩
  left_inv r := by
    apply Subtype.ext
    apply Subtype.ext
    apply Rat.ext
    · exact Int.natAbs_of_nonneg (Rat.num_nonneg.mpr r.1.2.1.le)
    · exact r.2.symm
  right_inv a := by
    apply Subtype.ext
    simp

theorem rationalDenFiber_card (q : ℕ) :
    Nat.card (rationalDenFiber q)=Nat.totient q := by
  rw [Nat.card_congr (rationalDenFiberEquiv q),Nat.card_eq_fintype_card,Fintype.card_coe]
  exact Nat.filter_coprime_Ico_eq_totient q 1

def rationalCycleTailWeight (p : ℝ) (Q : ℕ) (r : RationalCyclePoint) : ℝ :=
  if Q<r.1.den then actualDenominatorMass p (r.1.den:ℝ) else 0

theorem rationalCycleTailWeight_summable {p : ℝ} (hp : 1<p) (Q : ℕ) :
    Summable (rationalCycleTailWeight p Q) := by
  let C := ‖(cosTailErrorProfile_memLp p hp).toLp cosTailErrorProfile‖
  let D := ((2*Real.pi/9)*C)^p
  have hD : 0≤D := Real.rpow_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg) _
  have hs := (rationalCycle_den_rpow_summable (2*p+1) (by linarith)).mul_left D
  apply hs.of_nonneg_of_le
  · intro r
    unfold rationalCycleTailWeight
    split_ifs
    · unfold actualDenominatorMass
      exact powerMass_nonneg _ _
    · norm_num
  · intro r
    unfold rationalCycleTailWeight
    split_ifs
    · have hq0 : 0<(r.1.den:ℝ) := by exact_mod_cast Rat.den_pos r.1
      have hq1 : 1≤(r.1.den:ℝ) := by exact_mod_cast (Rat.den_pos r.1)
      have h := kernel_denominator_mass_upper hp.le hq1 _ (cosTailErrorProfile_memLp p hp)
      change actualDenominatorMass p (r.1.den:ℝ)≤D/(r.1.den:ℝ)^(2*p+1) at h
      simpa only [div_eq_mul_inv,Real.rpow_neg hq0.le] using h
    · exact mul_nonneg hD (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- The φ-weighted atom tail is exactly the mass over rational labels with
reduced denominator >Q, by the exact fiber bijection. -/
theorem actualRationalTailMass_eq_rationalCycle_tsum {p : ℝ} (hp : 1<p) (Q : ℕ) :
    actualRationalTailMass p Q = ∑' r : RationalCyclePoint,rationalCycleTailWeight p Q r := by
  have hs := rationalCycleTailWeight_summable hp Q
  have hf := (hs.hasSum.tsum_fiberwise (fun r : RationalCyclePoint => r.1.den)).tsum_eq
  rw [← hf]
  let f (q : ℕ) := if Q<q then (Nat.totient q:ℝ)*actualDenominatorMass p (q:ℝ) else 0
  have hterm (q : ℕ) :
      (∑' r : ↑((fun r : RationalCyclePoint => r.1.den) ⁻¹' {q}),rationalCycleTailWeight p Q r)=f q := by
    change (∑' r : rationalDenFiber q,rationalCycleTailWeight p Q r.1)=f q
    rw [← (rationalDenFiberEquiv q).symm.tsum_eq]
    have he (a : ↥(rationalDenNumerators q)) :
        rationalCycleTailWeight p Q ((rationalDenFiberEquiv q).symm a).1=
          if Q<q then actualDenominatorMass p (q:ℝ) else 0 := by
      have hq := ((rationalDenFiberEquiv q).symm a).2
      unfold rationalCycleTailWeight
      rw [hq]
    simp_rw [he,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
    rw [show (rationalDenNumerators q).card=Nat.totient q from Nat.filter_coprime_Ico_eq_totient q 1]
    unfold f
    split_ifs <;> simp
  simp_rw [hterm]
  unfold actualRationalTailMass
  let g (k : ℕ) := k+Q+1
  have hg : Function.Injective g := by intro i j h; dsimp [g] at h; omega
  have hsup : Function.support f ⊆ Set.range g := by
    intro k hk
    have hlt : Q<k := by
      by_contra h
      apply hk
      simp [f,h]
    refine ⟨k-Q-1,?_⟩
    dsimp [g]
    omega
  rw [← hg.tsum_eq hsup]
  apply tsum_congr
  intro k
  have hlt : Q<g k := by dsimp [g]; omega
  simp [f,hlt,g]

theorem rationalCycleTail_sharp_limit {p : ℝ} (hp : 1<p) :
    Tendsto (fun Q : ℕ => (Q:ℝ)^(2*p-1)*
      ∑' r : RationalCyclePoint,rationalCycleTailWeight p Q r) atTop
      (𝓝 (actualLimitingMass p*6/(Real.pi^2*(2*p-1)))) := by
  simp_rw [← actualRationalTailMass_eq_rationalCycle_tsum hp]
  exact actualRationalTailMass_sharp_limit hp

#print axioms rationalDenFiber_card
#print axioms actualRationalTailMass_eq_rationalCycle_tsum
#print axioms rationalCycleTail_sharp_limit
end SineSquareTail
