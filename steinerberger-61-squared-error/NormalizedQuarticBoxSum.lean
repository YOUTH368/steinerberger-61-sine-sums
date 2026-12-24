/- SPDX-License-Identifier: MIT -/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option warningAsError true
noncomputable section
open MeasureTheory Set Finset
open scoped ENNReal
namespace NormalizedQuarticBox

def rect (a b c d : ℝ) : Set (ℝ×ℝ) := Ioc a b ×ˢ Ioc c d

theorem rect_measurable (a b c d : ℝ) : MeasurableSet (rect a b c d) :=
  measurableSet_Ioc.prod measurableSet_Ioc

theorem rect_volume_ne_top (a b c d : ℝ) : volume (rect a b c d) ≠ ∞ := by
  unfold rect
  rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioc,Real.volume_Ioc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

theorem rect_volume_real (a b c d : ℝ) (hab : a≤b) (hcd : c≤d) :
    volume.real (rect a b c d)=(b-a)*(d-c) := by
  unfold rect
  rw [Measure.volume_eq_prod,measureReal_prod_prod,Real.volume_real_Ioc_of_le hab,
    Real.volume_real_Ioc_of_le hcd]

theorem rect_integral_lower (G : ℝ×ℝ→ℝ) (hG : Integrable G)
    (a b c d L : ℝ) (hab : a≤b) (hcd : c≤d)
    (hL : ∀ z∈rect a b c d,L≤G z) :
    L*(b-a)*(d-c)≤∫ z in rect a b c d,G z := by
  have hc : IntegrableOn (fun _ : ℝ×ℝ=>L) (rect a b c d) :=
    integrableOn_const (rect_volume_ne_top a b c d)
  have h := setIntegral_mono_on hc hG.integrableOn (rect_measurable a b c d) hL
  rw [setIntegral_const,smul_eq_mul,rect_volume_real a b c d hab hcd] at h
  linarith

/-- Sum lower bounds on pairwise disjoint half-open rectangles. The use of
Ioc avoids overlap at box boundaries; no partition of the whole plane is
required. -/
theorem rect_sum_lower {ι : Type*} (s : Finset ι) (a b c d L : ι→ℝ)
    (G : ℝ×ℝ→ℝ) (hG : Integrable G) (hG0 : ∀ z,0≤G z)
    (hab : ∀i∈s,a i≤b i) (hcd : ∀i∈s,c i≤d i)
    (hdisj : Set.Pairwise (↑s) (fun i j=>Disjoint (rect (a i) (b i) (c i) (d i)) (rect (a j) (b j) (c j) (d j))))
    (hL : ∀i∈s,∀z∈rect (a i) (b i) (c i) (d i),L i≤G z) :
    (∑ i∈s,L i*(b i-a i)*(d i-c i))≤∫ z,G z := by
  classical
  have hh : (∑ i∈s,L i*(b i-a i)*(d i-c i))≤
      ∑ i∈s,∫ z in rect (a i) (b i) (c i) (d i),G z :=
    sum_le_sum fun i hi=>rect_integral_lower G hG _ _ _ _ _ (hab i hi) (hcd i hi) (hL i hi)
  rw [←integral_biUnion_finset s (fun i _=>rect_measurable _ _ _ _) hdisj
    (fun i _=>hG.integrableOn)] at hh
  exact hh.trans (setIntegral_le_integral hG (Filter.Eventually.of_forall hG0))

/-- Two-dimensional finite box grid. Intervals need merely be pairwise
disjoint; actual density lower constants are explicit hypotheses. -/
theorem tripleGrid_lower {ι : Type*} (s : Finset ι) (a b A : ι→ℝ) (C : ι→ι→ℝ)
    (f : ℝ→ℝ) (ξ : ℝ)
    (hG : Integrable (fun z : ℝ×ℝ=>f z.1*f z.2*f (ξ-z.1-z.2)))
    (hf0 : ∀ x,0≤f x)
    (hab : ∀i∈s,a i≤b i)
    (hdisj : Set.Pairwise (↑s) (fun i j=>Disjoint (Ioc (a i) (b i)) (Ioc (a j) (b j))))
    (hA0 : ∀i∈s,0≤A i) (hC0 : ∀i∈s,∀j∈s,0≤C i j)
    (hA : ∀i∈s,∀x∈Ioc (a i) (b i),A i≤f x)
    (hC : ∀i∈s,∀j∈s,∀w∈Icc (ξ-b i-b j) (ξ-a i-a j),C i j≤f w) :
    (∑ i∈s,∑ j∈s,A i*A j*C i j*(b i-a i)*(b j-a j)) ≤
      ∫ z : ℝ×ℝ,f z.1*f z.2*f (ξ-z.1-z.2) := by
  classical
  have hd : Set.Pairwise (↑(s.product s)) (fun i j : ι×ι=>Disjoint (rect (a i.1) (b i.1) (a i.2) (b i.2)) (rect (a j.1) (b j.1) (a j.2) (b j.2))) := by
    intro i hi j hj hij
    obtain ⟨hi1,hi2⟩ := Finset.mem_product.1 hi
    obtain ⟨hj1,hj2⟩ := Finset.mem_product.1 hj
    rw [Set.disjoint_left]
    intro z hz hz'
    by_cases h : i.1=j.1
    · have hj' : i.2≠j.2 := fun h'=>hij (Prod.ext h h')
      exact Set.disjoint_left.1 (hdisj hi2 hj2 hj') hz.2 hz'.2
    · exact Set.disjoint_left.1 (hdisj hi1 hj1 h) hz.1 hz'.1
  have hh := rect_sum_lower (s.product s) (fun i=>a i.1) (fun i=>b i.1)
    (fun i=>a i.2) (fun i=>b i.2) (fun i=>A i.1*A i.2*C i.1 i.2)
    (fun z : ℝ×ℝ=>f z.1*f z.2*f (ξ-z.1-z.2)) hG
    (fun z=>mul_nonneg (mul_nonneg (hf0 _) (hf0 _)) (hf0 _))
    (fun i hi=>hab i.1 (Finset.mem_product.1 hi).1)
    (fun i hi=>hab i.2 (Finset.mem_product.1 hi).2) hd ?_
  · rw [←Finset.sum_product']; exact hh
  · intro i hi z hz
    obtain ⟨hi1,hi2⟩ := Finset.mem_product.1 hi
    have hu := hA i.1 hi1 z.1 hz.1
    have hv := hA i.2 hi2 z.2 hz.2
    have hw := hC i.1 hi1 i.2 hi2 (ξ-z.1-z.2)
      ⟨by linarith [hz.1.2,hz.2.2],by linarith [hz.1.1,hz.2.1]⟩
    exact mul_le_mul (mul_le_mul hu hv (hA0 i.2 hi2) (hf0 _)) hw
      (hC0 i.1 hi1 i.2 hi2) (mul_nonneg (hf0 _) (hf0 _))

#print axioms rect_sum_lower
#print axioms tripleGrid_lower
end NormalizedQuarticBox
