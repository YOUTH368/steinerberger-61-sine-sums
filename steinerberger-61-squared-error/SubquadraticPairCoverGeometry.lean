/- SPDX-License-Identifier: MIT -/
import SharpPairPointwise
set_option warningAsError true
noncomputable section
open Set
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global

/-- In a nearer-grid branch, a selected endpoint is a common root.
If the other selected root is internal, it must be a nearest-grid tie;
the strict gap assumption rules this out. -/
theorem nearer_endpoint_internal_impossible (a b j k : ℕ) (ha : 0<a) (hb : 0<b)
    (hj : j=0 ∨ j=a) (hk : 0<k) (hkb : k<b)
    (x : ℝ) (hx : x∈Icc (0:ℝ) 1)
    (hnearA : |x-(j:ℝ)/(a:ℝ)|=circleGap ((a:ℝ)*x)/(a:ℝ))
    (hnearB : |x-(k:ℝ)/(b:ℝ)|=circleGap ((b:ℝ)*x)/(b:ℝ))
    (hclose : circleGap ((a:ℝ)*x)/(a:ℝ)≤circleGap ((b:ℝ)*x)/(b:ℝ))
    (hgap : circleGap ((b:ℝ)*x)<1/2) : False := by
  have haR : 0<(a:ℝ) := by exact_mod_cast ha
  have hbR : 0<(b:ℝ) := by exact_mod_cast hb
  have hkR : (1:ℝ)≤k := by exact_mod_cast hk
  have hkbR : (k:ℝ)+1≤b := by exact_mod_cast hkb
  rcases hj with hj0|hja
  · have hA : circleGap ((a:ℝ)*x)/(a:ℝ)=x := by
      simpa [hj0,abs_of_nonneg hx.1] using hnearA.symm
    have hg : circleGap ((b:ℝ)*x)≤(b:ℝ)*x := by
      simpa [abs_of_nonneg (mul_nonneg hbR.le hx.1)] using circleGap_le_dist_int ((b:ℝ)*x) 0
    have hB : circleGap ((b:ℝ)*x)/(b:ℝ)=x := by
      apply le_antisymm
      · exact (div_le_iff₀ hbR).2 (by nlinarith only [hg])
      · exact hA.symm.trans_le hclose
    have hgapEq : circleGap ((b:ℝ)*x)=(b:ℝ)*x := by
      have h := (div_eq_iff hbR.ne').mp hB
      linarith only [h]
    have hdist := hnearB.trans hB
    by_cases hs : 0≤x-(k:ℝ)/(b:ℝ)
    · rw [abs_of_nonneg hs] at hdist
      have hzero : (k:ℝ)/(b:ℝ)=0 := by linarith
      have h := (div_eq_iff hbR.ne').mp hzero
      linarith
    · rw [abs_of_nonpos (le_of_not_ge hs)] at hdist
      have h : (k:ℝ)/(b:ℝ)=2*x := by linarith
      have h' := (div_eq_iff hbR.ne').mp h
      rw [hgapEq] at hgap
      nlinarith only [h',hgap,hkR]
  · have hA : circleGap ((a:ℝ)*x)/(a:ℝ)=1-x := by
      rw [←hnearA,hja,div_self haR.ne',abs_of_nonpos (by linarith [hx.2])]
      ring
    have hg : circleGap ((b:ℝ)*x)≤(b:ℝ)*(1-x) := by
      have h := circleGap_le_dist_int ((b:ℝ)*x) (b:ℤ)
      push_cast at h
      rw [abs_of_nonpos (by nlinarith [hx.2])] at h
      nlinarith only [h]
    have hB : circleGap ((b:ℝ)*x)/(b:ℝ)=1-x := by
      apply le_antisymm
      · exact (div_le_iff₀ hbR).2 (by nlinarith only [hg])
      · exact hA.symm.trans_le hclose
    have hgapEq : circleGap ((b:ℝ)*x)=(b:ℝ)*(1-x) := by
      have h := (div_eq_iff hbR.ne').mp hB
      linarith only [h]
    have hdist := hnearB.trans hB
    by_cases hs : x-(k:ℝ)/(b:ℝ)≤0
    · rw [abs_of_nonpos hs] at hdist
      have hone : (k:ℝ)/(b:ℝ)=1 := by linarith
      have h := (div_eq_iff hbR.ne').mp hone
      linarith
    · rw [abs_of_nonneg (le_of_not_ge hs)] at hdist
      have h : (k:ℝ)/(b:ℝ)=2*x-1 := by linarith
      have h' := (div_eq_iff hbR.ne').mp h
      rw [hgapEq] at hgap
      nlinarith only [h',hgap,hkbR]

/-- Selected numerators in the unit interval, with both ties and exact
roots excluded. If the two selected roots do not both lie in the common
endpoint class, the nearer root is internal; thus one of the two
subquadratic noncommon branches covers the point. -/
theorem selected_noncommon_has_internal_nearer (a b j k : ℕ) (ha : 0<a) (hb : 0<b)
    (hja : j≤a) (hkb : k≤b) (x : ℝ) (hx : x∈Icc (0:ℝ) 1)
    (hnearA : |x-(j:ℝ)/(a:ℝ)|=circleGap ((a:ℝ)*x)/(a:ℝ))
    (hnearB : |x-(k:ℝ)/(b:ℝ)|=circleGap ((b:ℝ)*x)/(b:ℝ))
    (hnc : ¬((j=0∨j=a) ∧ (k=0∨k=b)))
    (hgapA0 : 0<circleGap ((a:ℝ)*x)) (hgapB0 : 0<circleGap ((b:ℝ)*x))
    (hgapA : circleGap ((a:ℝ)*x)<1/2) (hgapB : circleGap ((b:ℝ)*x)<1/2) :
    (0<j ∧ j<a ∧ x≠(j:ℝ)/(a:ℝ) ∧
      circleGap ((a:ℝ)*x)/(a:ℝ)≤circleGap ((b:ℝ)*x)/(b:ℝ)) ∨
    (0<k ∧ k<b ∧ x≠(k:ℝ)/(b:ℝ) ∧
      circleGap ((b:ℝ)*x)/(b:ℝ)≤circleGap ((a:ℝ)*x)/(a:ℝ)) := by
  have haR : 0<(a:ℝ) := by exact_mod_cast ha
  have hbR : 0<(b:ℝ) := by exact_mod_cast hb
  have hxj : x≠(j:ℝ)/(a:ℝ) := by
    intro h
    have he : |x-(j:ℝ)/(a:ℝ)|=0 := by rw [h,sub_self,abs_zero]
    rw [he] at hnearA
    exact (div_pos hgapA0 haR).ne' hnearA.symm
  have hxk : x≠(k:ℝ)/(b:ℝ) := by
    intro h
    have he : |x-(k:ℝ)/(b:ℝ)|=0 := by rw [h,sub_self,abs_zero]
    rw [he] at hnearB
    exact (div_pos hgapB0 hbR).ne' hnearB.symm
  rcases le_total (circleGap ((a:ℝ)*x)/(a:ℝ)) (circleGap ((b:ℝ)*x)/(b:ℝ)) with hh|hh
  · left
    have hjint : 0<j ∧ j<a := by
      by_contra! h
      have hjend : j=0∨j=a := by omega
      have hkint : 0<k ∧ k<b := by
        have hh' : ¬(k=0∨k=b) := fun h' => hnc ⟨hjend,h'⟩
        omega
      exact nearer_endpoint_internal_impossible a b j k ha hb hjend hkint.1 hkint.2 x hx hnearA hnearB hh hgapB
    exact ⟨hjint.1,hjint.2,hxj,hh⟩
  · right
    have hkint : 0<k ∧ k<b := by
      by_contra! h
      have hkend : k=0∨k=b := by omega
      have hjint : 0<j ∧ j<a := by
        have hh' : ¬(j=0∨j=a) := fun h' => hnc ⟨h',hkend⟩
        omega
      exact nearer_endpoint_internal_impossible b a k j hb ha hkend hjint.1 hjint.2 x hx hnearB hnearA hh hgapA
    exact ⟨hkint.1,hkint.2,hxk,hh⟩

#print axioms nearer_endpoint_internal_impossible
#print axioms selected_noncommon_has_internal_nearer
end SineSquareTail
