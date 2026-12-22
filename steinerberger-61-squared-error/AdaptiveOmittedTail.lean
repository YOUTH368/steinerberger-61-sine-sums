/- SPDX-License-Identifier: MIT -/
import AdaptiveCenterWeighted
set_option warningAsError true
noncomputable section
open Finset
namespace SineSquareTail

theorem adaptiveCenterFiber_card_le (S : Finset RationalCyclePoint) (q : ℕ)
    (hS : ∀ r∈S,r.1.den=q) : S.card≤q := by
  classical
  have hmaps : Set.MapsTo adaptiveNumerator (↑S : Set RationalCyclePoint) (↑(range q) : Set ℕ) := by
    intro r hr
    exact Finset.mem_range.mpr (by simpa only [hS r hr] using adaptiveNumerator_lt r)
  have hinj : Set.InjOn adaptiveNumerator (↑S : Set RationalCyclePoint) := by
    intro r hr s hs h
    exact adaptiveNumerator_injective_same_den r s ((hS r hr).trans (hS s hs).symm) h
  exact (Finset.card_le_card_of_injOn adaptiveNumerator hmaps hinj).trans_eq (Finset.card_range q)

/-- Any finite set of actual centers has the denominator counting bound
by q without needing the exact totient enumeration. -/
theorem adaptiveCenter_denWeight_bound (S : Finset RationalCyclePoint) (M : ℕ)
    (hS : ∀ r∈S,r.1.den≤M) (w : ℕ→ℝ)
    (hw : ∀ q∈positiveDenominators M,0≤w q) :
    (∑ r∈S, w r.1.den)≤∑ q∈positiveDenominators M,(q:ℝ)*w q := by
  classical
  have hmaps : ∀ r∈S,r.1.den∈positiveDenominators M := by
    intro r hr
    exact Finset.mem_erase.mpr ⟨(Rat.den_pos r.1).ne',Finset.mem_range.mpr (Nat.lt_succ_of_le (hS r hr))⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun r => w r.1.den)]
  apply Finset.sum_le_sum
  intro q hq
  let A := S.filter (fun r => r.1.den=q)
  have hA : ∀ r∈A,r.1.den=q := fun r hr => (Finset.mem_filter.mp hr).2
  have hc := adaptiveCenterFiber_card_le A q hA
  calc
    _ = ∑ r∈A,w q := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [hA r hr]
    _ = (A.card:ℝ)*w q := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hw q hq)

/-- Uniform omitted profile majorant: both large and small rescaled windows
obey the same summable q^(-p-1) bound with exterior scale lambda. -/
theorem adaptiveOmitted_majorant (n M q : ℕ) (hn : 0<n) (hM : 0<M) (hq : 0<q)
    (p : ℝ) (hp : 1<p) :
    let R := adaptiveRescaledRadius n M q
    let L := (8:ℝ)^(p-1)*(n:ℝ)^(1-p)*(M:ℝ)^(p-1)
    (1≤R → (q:ℝ)^(-3*p)*R^(1-p)≤L*(q:ℝ)^(-p-1)) ∧
    (R<1 → (q:ℝ)^(-2*p)≤L*(q:ℝ)^(-p-1)) := by
  let R := adaptiveRescaledRadius n M q
  let L := (8:ℝ)^(p-1)*(n:ℝ)^(1-p)*(M:ℝ)^(p-1)
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hM0 : 0<(M:ℝ) := by exact_mod_cast hM
  have hq0 : 0<(q:ℝ) := by exact_mod_cast hq
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hR : 0<R := by unfold R adaptiveRescaledRadius; positivity
  have hL : 0≤L := by unfold L; positivity
  have he : R^(1-p)=L*(q:ℝ)^(p-1) := by
    unfold R adaptiveRescaledRadius L
    rw [Real.div_rpow hn0.le (by positivity),Real.mul_rpow (by positivity) hM0.le,
      Real.mul_rpow (by norm_num) hq0.le]
    rw [show 1-p= -(p-1) by ring]
    simp only [Real.rpow_neg (by norm_num : 0≤(8:ℝ)),Real.rpow_neg hq0.le,
      Real.rpow_neg hM0.le]
    field_simp [(Real.rpow_pos_of_pos hq0 (p-1)).ne',(Real.rpow_pos_of_pos hM0 (p-1)).ne',
      (Real.rpow_pos_of_pos (by norm_num : 0<(8:ℝ)) (p-1)).ne']
  constructor
  · intro _
    rw [he]
    calc
      _ = L*((q:ℝ)^(-3*p)*(q:ℝ)^(p-1)) := by ring
      _ = L*(q:ℝ)^(-2*p-1) := by rw [← Real.rpow_add hq0]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)) hL
  · intro hsmall
    have hpow : 1≤R^(1-p) := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos hR hsmall.le (show 1-p≤0 by linarith)
    rw [he] at hpow
    have hdiv : (q:ℝ)^(-(p-1))≤L := by
      rw [Real.rpow_neg hq0.le,← one_div]
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hq0 _)).2 (by simpa only [mul_comm] using hpow)
    calc
      _ = (q:ℝ)^(-(p-1))*(q:ℝ)^(-p-1) := by rw [← Real.rpow_add hq0]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hdiv (Real.rpow_nonneg hq0.le _)

/-- Summing omitted profile masses at either radius regime costs only the
single exterior error lambda; no floor split or logarithmic factor. -/
theorem adaptiveOmitted_sum_bound (S : Finset RationalCyclePoint) (n M : ℕ)
    (hn : 0<n) (hM : 0<M) (hS : ∀ r∈S,r.1.den≤M) (p K : ℝ) (hp : 1<p)
    (hK : 0≤K) (T : RationalCyclePoint→ℝ)
    (hlarge : ∀ r∈S,1≤adaptiveRescaledRadius n M r.1.den →
      T r≤K*(r.1.den:ℝ)^(-3*p)*(adaptiveRescaledRadius n M r.1.den)^(1-p))
    (hsmall : ∀ r∈S,adaptiveRescaledRadius n M r.1.den<1 →
      T r≤K*(r.1.den:ℝ)^(-2*p)) :
    (∑ r∈S,T r)≤ K*(8:ℝ)^(p-1)*(powerSeriesConst (-p))*
      ((n:ℝ)^(1-p)*(M:ℝ)^(p-1)) := by
  let L := (8:ℝ)^(p-1)*(n:ℝ)^(1-p)*(M:ℝ)^(p-1)
  have hL : 0≤L := by unfold L; positivity
  have hpoint (r : RationalCyclePoint) (hr : r∈S) :
      T r≤(K*L)*(r.1.den:ℝ)^(-p-1) := by
    have h := adaptiveOmitted_majorant n M r.1.den hn hM (Rat.den_pos r.1) p hp
    by_cases hR : 1≤adaptiveRescaledRadius n M r.1.den
    · refine (hlarge r hr hR).trans ?_
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (h.1 hR) hK).trans_eq (by ring)
    · exact ((hsmall r hr (lt_of_not_ge hR)).trans
        (mul_le_mul_of_nonneg_left (h.2 (lt_of_not_ge hR)) hK)).trans_eq (by ring)
  have hden := adaptiveCenter_denWeight_bound S M hS (fun q => (q:ℝ)^(-p-1))
    (fun q _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have he : (∑ q∈positiveDenominators M,(q:ℝ)*(q:ℝ)^(-p-1)) =
      denominatorPowerSum M (-p) := by
    unfold denominatorPowerSum
    apply Finset.sum_congr rfl
    intro q hq
    have hq0 : 0<(q:ℝ) := by exact_mod_cast (positiveDenominators_bounds hq).1
    calc
      _ = (q:ℝ)^(1:ℝ)*(q:ℝ)^(-p-1) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hq0]; congr 1; ring
  rw [he] at hden
  have hs := denominatorPowerSum_le M hM (-p) 0 (by norm_num) (by linarith)
  simp only [Real.rpow_zero,one_mul,sub_zero] at hs
  calc
    _ ≤ ∑ r∈S,(K*L)*(r.1.den:ℝ)^(-p-1) := Finset.sum_le_sum hpoint
    _ = (K*L)*∑ r∈S,(r.1.den:ℝ)^(-p-1) := by rw [Finset.mul_sum]
    _ ≤ (K*L)*powerSeriesConst (-p) := mul_le_mul_of_nonneg_left (hden.trans hs) (mul_nonneg hK hL)
    _ = _ := by unfold L; ring

#print axioms adaptiveOmitted_majorant
#print axioms adaptiveOmitted_sum_bound
end SineSquareTail
