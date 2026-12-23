/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
set_option warningAsError true
noncomputable section
open Finset
namespace SharpGrouping

/-- The finite grouped profile: the assigned rational root is the nearest
root of mode m exactly on the corresponding scaled half-cell. -/
def groupedFiniteTail {ι : Type*} (S : Finset ι) (m w : ι→ℝ) (T : ℝ→ℝ)
    (n y : ℝ) : ℝ :=
  ∑ j∈S, w j * (if |m j*y|≤n/2 then T (m j*y/n) else 0)

def groupedFiniteLimit {ι : Type*} (S : Finset ι) (m w : ι→ℝ) (K : ℝ→ℝ)
    (y : ℝ) : ℝ :=
  ∑ j∈S,w j*K (m j*y)

/-- Signed modewise midpoint and exterior estimates combine with exactly
the coefficient mass, not the number of active modes. -/
theorem groupedFinite_difference_bound {ι : Type*} (S : Finset ι) (m w : ι→ℝ)
    (T K : ℝ→ℝ) {n C y : ℝ} (_hn : 0<n) (_hC : 0≤C) (hy : y≠0)
    (hm : ∀ j∈S,0<m j) (hw : ∀ j∈S,0≤w j)
    (hmid : ∀ t : ℝ,t≠0 → |t|≤n/2 → |T (t/n)-K t|≤C/n)
    (hout : ∀ t : ℝ,n/2 < |t| → |K t|≤C/n) :
    |groupedFiniteTail S m w T n y-groupedFiniteLimit S m w K y|≤(∑ j∈S,w j)*(C/n) := by
  classical
  let F j := if |m j*y|≤n/2 then T (m j*y/n) else 0
  have hmode (j : ι) (hj : j∈S) : |F j-K (m j*y)|≤C/n := by
    by_cases hcell : |m j*y|≤n/2
    · dsimp [F]
      rw [if_pos hcell]
      exact hmid _ (mul_ne_zero (hm j hj).ne' hy) hcell
    · dsimp [F]
      rw [if_neg hcell,zero_sub,abs_neg]
      exact hout _ (lt_of_not_ge hcell)
  change |(∑ j∈S,w j*F j)-(∑ j∈S,w j*K (m j*y))|≤_
  rw [←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j∈S,|w j*F j-w j*K (m j*y)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ j∈S,w j*(C/n) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [←mul_sub,abs_mul,abs_of_nonneg (hw j hj)]
      exact mul_le_mul_of_nonneg_left (hmode j hj) (hw j hj)
    _ = _ := by rw [Finset.sum_mul]

/-- Both grouped profiles have a common denominator-dependent envelope.
The hypothesis on J is needed only for positive arguments. -/
theorem groupedFinite_common_envelope {ι : Type*} (S : Finset ι) (m w : ι→ℝ)
    (T K J : ℝ→ℝ) {n q y : ℝ} (_hn : 0<n) (hq : 0<q) (hy : y≠0)
    (hm : ∀ j∈S,q≤m j) (hw : ∀ j∈S,0≤w j)
    (hJ : ∀ t>0,0≤J t)
    (hanti : ∀ a b : ℝ,0<a → a≤b → J b≤J a)
    (hT : ∀ t : ℝ,t≠0 → |t|≤n/2 → |T (t/n)|≤J |t|)
    (hK : ∀ t : ℝ,t≠0 → |K t|≤J |t|) :
    |groupedFiniteTail S m w T n y|≤(∑ j∈S,w j)*J (q*|y|) ∧
      |groupedFiniteLimit S m w K y|≤(∑ j∈S,w j)*J (q*|y|) := by
  classical
  have hqpos : 0<q*|y| := mul_pos hq (abs_pos.mpr hy)
  have hJq : 0≤J (q*|y|) := hJ _ hqpos
  have hden (j : ι) (hj : j∈S) : J |m j*y|≤J (q*|y|) := by
    have hm0 : 0<m j := hq.trans_le (hm j hj)
    apply hanti _ _ hqpos
    rw [abs_mul,abs_of_nonneg hm0.le]
    exact mul_le_mul_of_nonneg_right (hm j hj) (abs_nonneg _)
  have htail (j : ι) (hj : j∈S) :
      abs (if |m j*y|≤n/2 then T (m j*y/n) else 0)≤J (q*|y|) := by
    by_cases hcell : |m j*y|≤n/2
    · rw [if_pos hcell]
      exact (hT _ (mul_ne_zero (hq.trans_le (hm j hj)).ne' hy) hcell).trans (hden j hj)
    · rw [if_neg hcell,abs_zero]
      exact hJq
  have hlim (j : ι) (hj : j∈S) : |K (m j*y)|≤J (q*|y|) :=
    (hK _ (mul_ne_zero (hq.trans_le (hm j hj)).ne' hy)).trans (hden j hj)
  have hsum (F : ι→ℝ) (hF : ∀ j∈S,|F j|≤J (q*|y|)) :
      |∑ j∈S,w j*F j|≤(∑ j∈S,w j)*J (q*|y|) := by
    calc
      _ ≤ ∑ j∈S,|w j*F j| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ j∈S,w j*J (q*|y|) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul,abs_of_nonneg (hw j hj)]
        exact mul_le_mul_of_nonneg_left (hF j hj) (hw j hj)
      _ = _ := by rw [Finset.sum_mul]
  exact ⟨hsum _ htail,hsum _ hlim⟩

private theorem grouped_rpow_difference_le {p x y B : ℝ} (hp : 1≤p)
    (hx : x∈Set.Icc 0 B) (hy : y∈Set.Icc 0 B) :
    |x^p-y^p|≤p*B^(p-1)*|x-y| := by
  have hderiv (z : ℝ) : HasDerivAt (fun a : ℝ => a^p) (p*z^(p-1)) z :=
    Real.hasDerivAt_rpow_const (Or.inr hp)
  have hbound (z : ℝ) (hz : z∈Set.Icc 0 B) :
      ‖deriv (fun a : ℝ => a^p) z‖≤p*B^(p-1) := by
    rw [(hderiv z).deriv,Real.norm_eq_abs,abs_of_nonneg (by positivity [hz.1])]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz.1 hz.2 (sub_nonneg.mpr hp)) (by linarith)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜:=ℝ)
    (f:=fun a : ℝ=>a^p) (s:=Set.Icc 0 B)
    (fun z _=>(hderiv z).differentiableAt) hbound (convex_Icc 0 B) hy hx
  simpa only [Real.norm_eq_abs] using h

/-- Two complementary pointwise power-error bounds for the sharp profile
comparison. Their minimum, unlike the first bound alone, is integrable
with the sharp subquadratic rate. -/
theorem grouped_power_difference_min {p A J C n u v : ℝ} (hp : 1<p)
    (hA : 0≤A) (hJ : 0≤J) (hC : 1≤C) (_hn : 0<n)
    (hu : |u|≤A*J) (hv : |v|≤A*J) (hdiff : |u-v|≤A*(C/n)) :
    abs (|u|^p-|v|^p)≤p*C*A^p*min (J^(p-1)/n) (J^p) := by
  have hp0 : 0<p := by linarith
  have hC0 : 0≤C := by linarith
  have hB : 0≤A*J := mul_nonneg hA hJ
  have hm := grouped_rpow_difference_le hp.le
    (show |u|∈Set.Icc 0 (A*J) from ⟨abs_nonneg _,hu⟩)
    (show |v|∈Set.Icc 0 (A*J) from ⟨abs_nonneg _,hv⟩)
  have h1 : abs (|u|^p-|v|^p)≤p*C*A^p*(J^(p-1)/n) := by
    calc
      _ ≤ p*(A*J)^(p-1)*abs (|u|-|v|) := hm
      _ ≤ p*(A*J)^(p-1)*(A*(C/n)) :=
        mul_le_mul_of_nonneg_left ((abs_abs_sub_abs_le_abs_sub _ _).trans hdiff) (by positivity)
      _ = _ := by
        rw [Real.mul_rpow hA hJ]
        have he : A^(p-1)*A=A^p := by
          calc
            _ = A^(p-1)*A^(1:ℝ) := by rw [Real.rpow_one]
            _ = A^(p-1+1) := (Real.rpow_add_of_nonneg hA (by linarith) (by norm_num)).symm
            _ = _ := by congr 1; ring
        rw [show p*(A^(p-1)*J^(p-1))*(A*(C/n)) =
            p*C*(A^(p-1)*A)*(J^(p-1)/n) by ring,he]
  have hhU : |u|^p≤(A*J)^p := Real.rpow_le_rpow (abs_nonneg _) hu hp0.le
  have hhV : |v|^p≤(A*J)^p := Real.rpow_le_rpow (abs_nonneg _) hv hp0.le
  have h2 : abs (|u|^p-|v|^p)≤p*C*A^p*J^p := by
    have hbase : abs (|u|^p-|v|^p)≤(A*J)^p := by
      rw [abs_le]
      constructor
      · linarith [Real.rpow_nonneg (abs_nonneg u) p]
      · linarith [Real.rpow_nonneg (abs_nonneg v) p]
    refine hbase.trans ?_
    rw [Real.mul_rpow hA hJ]
    have hpc : 1≤p*C := by nlinarith [mul_nonneg (by linarith : 0≤p-1) (by linarith : 0≤C-1)]
    calc
      _ = 1*(A^p*J^p) := by ring
      _ ≤ (p*C)*(A^p*J^p) := mul_le_mul_of_nonneg_right hpc (by positivity)
      _ = _ := by ring
  rw [mul_min_of_nonneg _ _ (by positivity : 0≤p*C*A^p)]
  exact le_min h1 h2

#print axioms groupedFinite_difference_bound
#print axioms groupedFinite_common_envelope
#print axioms grouped_power_difference_min
end SharpGrouping
