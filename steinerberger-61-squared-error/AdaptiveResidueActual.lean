/- SPDX-License-Identifier: MIT -/
import AdaptiveGridGeometry
import AdaptiveResidueMoment
set_option warningAsError true
noncomputable section
open Finset
namespace SineSquareTail
open SineGeneralP Stein61 Stein61Rate Stein61Fourier Stein61Global

/-- Exact identification between real circle gaps and reduced modular residues. -/
theorem circleGap_natRatio (s x : ℕ) (hs : 0<s) :
    circleGap ((x:ℝ)/(s:ℝ)) =
      (min (x%s) (s-x%s):ℕ)/(s:ℝ) := by
  have hs0 : 0<(s:ℝ) := by exact_mod_cast hs
  have hmod : x%s≤s := (Nat.mod_lt x hs).le
  unfold circleGap
  rw [Int.fract_div_natCast_eq_div_natCast_mod]
  have he : 1-(x%s:ℕ)/(s:ℝ)=((s-x%s:ℕ):ℝ)/(s:ℝ) := by
    rw [Nat.cast_sub hmod]
    field_simp
  rw [he]
  by_cases h : x%s≤s-x%s
  · rw [min_eq_left h,min_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast h) hs0.le)]
  · have h' : s-x%s≤x%s := le_of_not_ge h
    rw [min_eq_right h',min_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast h') hs0.le)]

theorem inverse_circleGap_natRatio (s x : ℕ) (hs : 0<s) :
    (circleGap ((x:ℝ)/(s:ℝ)))⁻¹ = reducedResidueInverse s (x%s) := by
  rw [circleGap_natRatio s x hs]
  unfold reducedResidueInverse
  rw [inv_div]

/-- For q=d*s and m=d*c with coprime reduced factors, the full finite sum
over residues having nonzero circle gap has the uniform p>1 bound. -/
theorem actual_residue_pMoment_uniform (d s c : ℕ) (hd : 0<d) (hs : 0<s)
    (hc : Nat.Coprime s c) (p : ℝ) (hp : 1<p) :
    (∑ a∈(range (d*s)).filter (fun a => (c*a)%s≠0),
      ((circleGap ((((d*c:ℕ):ℝ)*(a:ℝ))/((d*s:ℕ):ℝ)))⁻¹)^p) ≤
      2*((d*s:ℕ):ℝ)^p * (∑' j : ℕ, (j:ℝ)^(-p)) := by
  have hd0 : 0<(d:ℝ) := by exact_mod_cast hd
  have hs0 : 0<(s:ℝ) := by exact_mod_cast hs
  calc
    _ = nonzeroResidueSum d s c (fun j => (reducedResidueInverse s j)^p) := by
      unfold nonzeroResidueSum
      apply Finset.sum_congr rfl
      intro a _
      have he : ((d*c:ℕ):ℝ)*(a:ℝ)/((d*s:ℕ):ℝ)=((c*a:ℕ):ℝ)/(s:ℝ) := by
        push_cast
        field_simp [hd0.ne',hs0.ne']
      rw [he,inverse_circleGap_natRatio s (c*a) hs]
    _ ≤ _ := reducedResidue_pMoment_uniform d s c hd hs hc p hp

theorem coprime_reduced_residue_pMoment_uniform (d s c : ℕ) (hd : 0<d)
    (hs : 1<s) (hc : Nat.Coprime s c) (p : ℝ) (hp : 1<p) :
    (∑ a∈(range (d*s)).filter (fun a => Nat.Coprime (d*s) a),
      ((circleGap ((((d*c:ℕ):ℝ)*(a:ℝ))/((d*s:ℕ):ℝ)))⁻¹)^p) ≤
      2*((d*s:ℕ):ℝ)^p * (∑' j : ℕ, (j:ℝ)^(-p)) := by
  have hsub : (range (d*s)).filter (fun a => Nat.Coprime (d*s) a)⊆
      (range (d*s)).filter (fun a => (c*a)%s≠0) := by
    intro a ha
    obtain ⟨haR,haC⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨haR,?_⟩
    intro hzero
    have hD : s∣c*a := Nat.dvd_of_mod_eq_zero hzero
    have hA : s∣a := hc.dvd_of_dvd_mul_left hD
    have hcop : Nat.Coprime s a := Nat.Coprime.of_dvd_left (dvd_mul_left s d) haC
    exact (ne_of_gt hs) (hcop.eq_one_of_dvd hA)
  apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => ?_)).trans
    (actual_residue_pMoment_uniform d s c hd (by omega) hc p hp)
  exact Real.rpow_nonneg (inv_nonneg.mpr (circleGap_bounds _).1) _

/-- Actual integer frequency and denominator, requiring only nonresonance
q ∤ m. The sum is over all reduced residue numerators 0≤a<q. -/
theorem coprime_frequency_pMoment_uniform (q m : ℕ) (hq : 0<q)
    (hnr : ¬q∣m) (p : ℝ) (hp : 1<p) :
    (∑ a∈(range q).filter (fun a => Nat.Coprime q a),
      ((circleGap (((m:ℝ)*(a:ℝ))/(q:ℝ)))⁻¹)^p) ≤
      2*(q:ℝ)^p * (∑' j : ℕ, (j:ℝ)^(-p)) := by
  let d := Nat.gcd q m
  let s := q/d
  let c := m/d
  have hd : 0<d := Nat.gcd_pos_of_pos_left m hq
  have hqeq : d*s=q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q m)
  have hmeq : d*c=m := Nat.mul_div_cancel' (Nat.gcd_dvd_right q m)
  have hc : Nat.Coprime s c := Nat.coprime_div_gcd_div_gcd hd
  have hs : 1<s := by
    by_cases h : s=0
    · rw [h,mul_zero] at hqeq
      omega
    · by_contra! hh
      have h1 : s=1 := le_antisymm hh (Nat.one_le_iff_ne_zero.mpr h)
      rw [h1,mul_one] at hqeq
      apply hnr
      rw [← hqeq,← hmeq]
      exact dvd_mul_right d c
  simpa only [hqeq,hmeq] using coprime_reduced_residue_pMoment_uniform d s c hd hs hc p hp

#print axioms coprime_frequency_pMoment_uniform
#print axioms circleGap_natRatio
#print axioms actual_residue_pMoment_uniform
end SineSquareTail
