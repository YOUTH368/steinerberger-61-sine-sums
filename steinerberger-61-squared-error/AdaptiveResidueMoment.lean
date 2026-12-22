/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
set_option warningAsError true
noncomputable section
open Finset
namespace SineGeneralP

/-- Multiplication by a unit modulo s has at most d preimages in a full
block of length d*s, obtained by the quotient a/s. -/
theorem residue_fiber_card_bound (d s c j : ℕ) (hs : 0<s)
    (hc : Nat.Coprime s c) :
    ((range (d*s)).filter (fun a => (c*a)%s=j)).card ≤ d := by
  have hcard : ((range (d*s)).filter (fun a => (c*a)%s=j)).card ≤ (range d).card := by
    apply Finset.card_le_card_of_injOn (fun a : ℕ => a/s)
    · intro a ha
      have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hs).2 ha')
    · intro a ha b hb hab
      have hma := (Finset.mem_filter.mp ha).2
      have hmb := (Finset.mem_filter.mp hb).2
      have hm : c*a ≡ c*b [MOD s] := hma.trans hmb.symm
      have hmod : a%s=b%s := Nat.ModEq.cancel_left_of_coprime hc hm
      have ha' := Nat.mod_add_div a s
      have hb' := Nat.mod_add_div b s
      change a/s=b/s at hab
      rw [hmod,hab] at ha'
      exact ha'.symm.trans hb'
  simpa only [Finset.card_range] using hcard

def nonzeroResidueSum (d s c : ℕ) (f : ℕ→ℝ) : ℝ :=
  ∑ a∈(range (d*s)).filter (fun a => (c*a)%s≠0), f ((c*a)%s)

/-- Finite weighted multiplicity bound with arbitrary nonnegative residue weights. -/
theorem nonzeroResidueSum_le (d s c : ℕ) (hs : 0<s) (hc : Nat.Coprime s c)
    (f : ℕ→ℝ) (hf : ∀ j, 0≤f j) :
    nonzeroResidueSum d s c f ≤ (d:ℝ)*∑ j∈(range s).erase 0, f j := by
  classical
  let A := (range (d*s)).filter (fun a => (c*a)%s≠0)
  let B := (range s).erase 0
  let map : ℕ→ℕ := fun a => (c*a)%s
  have hmaps : ∀ a∈A, map a∈B := by
    intro a ha
    exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp ha).2,
      Finset.mem_range.mpr (Nat.mod_lt _ hs)⟩
  unfold nonzeroResidueSum
  change (∑ a∈A, f (map a)) ≤ (d:ℝ)*∑ j∈B, f j
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun a => f (map a)), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hconst : (∑ a∈A.filter (fun a => map a=j), f (map a)) =
      ((A.filter (fun a => map a=j)).card:ℝ)*f j := by
    calc
      _ = ∑ a∈A.filter (fun a => map a=j), f j := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [(Finset.mem_filter.mp ha).2]
      _ = _ := by simp
  rw [hconst]
  apply mul_le_mul_of_nonneg_right _ (hf j)
  exact_mod_cast (Finset.card_le_card (show A.filter (fun a => map a=j)⊆
      (range (d*s)).filter (fun a => (c*a)%s=j) from by
    intro a ha
    have h := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h.1).1,h.2⟩)).trans
      (residue_fiber_card_bound d s c j hs hc)

def reducedResidueInverse (s j : ℕ) : ℝ := (s:ℝ)/((min j (s-j):ℕ):ℝ)

/-- The symmetric circular-residue moment reduces to twice the ordinary
positive reciprocal-power sum by splitting at the midpoint. -/
theorem circularResiduePowerSum_le (s : ℕ) (_hs : 0<s) (p : ℝ) (_hp : 0≤p) :
    (∑ j∈(range s).erase 0, (reducedResidueInverse s j)^p) ≤
      2*(s:ℝ)^p*∑ j∈(range s).erase 0, ((j:ℝ)⁻¹)^p := by
  classical
  let B := (range s).erase 0
  let g : ℕ→ℝ := fun j => ((j:ℝ)⁻¹)^p
  have hg : ∀ j, 0≤g j := fun j => Real.rpow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _
  have hrev : (∑ j∈B, g (s-j))=∑ j∈B,g j := by
    apply Finset.sum_bij (fun j _ => s-j)
    · intro j hj
      have hj0 := (Finset.mem_erase.mp hj).1
      have hjS := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
      exact Finset.mem_erase.mpr ⟨by omega,Finset.mem_range.mpr (by omega)⟩
    · intro j hj k hk h
      have hjS := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
      have hkS := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
      omega
    · intro k hk
      have hk0 := (Finset.mem_erase.mp hk).1
      have hkS := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
      exact ⟨s-k,Finset.mem_erase.mpr ⟨by omega,Finset.mem_range.mpr (by omega)⟩,by omega⟩
    · intro j _
      rfl
  have hpoint (j : ℕ) : (reducedResidueInverse s j)^p ≤ (s:ℝ)^p*(g j+g (s-j)) := by
    unfold reducedResidueInverse
    rw [div_eq_mul_inv,Real.mul_rpow (Nat.cast_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _))]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    by_cases hj : j≤s-j
    · rw [min_eq_left hj]
      exact le_add_of_nonneg_right (hg _)
    · rw [min_eq_right (le_of_not_ge hj)]
      exact le_add_of_nonneg_left (hg _)
  calc
    _ ≤ ∑ j∈B,(s:ℝ)^p*(g j+g (s-j)) := Finset.sum_le_sum fun j _ => hpoint j
    _ = _ := by rw [← Finset.mul_sum,Finset.sum_add_distrib,hrev]; ring

/-- Direct pth moment: no logarithm from bounding a maximum times an l¹
sum. At p>1, the finite reciprocal-power sum is uniformly bounded. -/
theorem reducedResidue_pMoment_le (d s c : ℕ) (hs : 0<s) (hc : Nat.Coprime s c)
    (p : ℝ) (hp : 1<p) :
    nonzeroResidueSum d s c (fun j => (reducedResidueInverse s j)^p) ≤
      2*(d:ℝ)*(s:ℝ)^p*∑ j∈(range s).erase 0, ((j:ℝ)⁻¹)^p := by
  have hn : ∀ j,0≤(reducedResidueInverse s j)^p :=
    fun j => Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
  have h := (nonzeroResidueSum_le d s c hs hc _ hn).trans
    (mul_le_mul_of_nonneg_left (circularResiduePowerSum_le s hs p (by linarith)) (Nat.cast_nonneg d))
  calc
    _ ≤ (d:ℝ)*(2*(s:ℝ)^p*∑ j∈(range s).erase 0, ((j:ℝ)⁻¹)^p) := h
    _ = _ := by ring

/-- The actual p>1 reciprocal moment has a uniform q^p bound, with
q=d*s, without any logarithm. -/
theorem reducedResidue_pMoment_uniform (d s c : ℕ) (hd : 0<d) (hs : 0<s)
    (hc : Nat.Coprime s c) (p : ℝ) (hp : 1<p) :
    nonzeroResidueSum d s c (fun j => (reducedResidueInverse s j)^p) ≤
      2*((d*s:ℕ):ℝ)^p * (∑' j : ℕ, (j:ℝ)^(-p)) := by
  have hd0 : 0<(d:ℝ) := by exact_mod_cast hd
  have hd1 : (1:ℝ)≤d := by exact_mod_cast hd
  have hs0 : 0<(s:ℝ) := by exact_mod_cast hs
  have hsum : Summable (fun j : ℕ => (j:ℝ)^(-p)) :=
    (Real.summable_nat_rpow (p := -p)).mpr (by linarith)
  have htail : (∑ j∈(range s).erase 0, ((j:ℝ)⁻¹)^p) ≤
      ∑' j : ℕ,(j:ℝ)^(-p) := by
    calc
      _ = ∑ j∈(range s).erase 0, (j:ℝ)^(-p) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← Real.rpow_neg_one,← Real.rpow_mul (Nat.cast_nonneg _),neg_one_mul]
      _ ≤ _ := hsum.sum_le_tsum _ (fun j _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hdPow : (d:ℝ)≤(d:ℝ)^p := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hd1 hp.le
  have hfactor : 2*(d:ℝ)*(s:ℝ)^p≤2*((d*s:ℕ):ℝ)^p := by
    rw [Nat.cast_mul,Real.mul_rpow hd0.le hs0.le]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdPow (by norm_num : (0:ℝ)≤2)) (Real.rpow_nonneg hs0.le p)
  calc
    _ ≤ 2*(d:ℝ)*(s:ℝ)^p*(∑ j∈(range s).erase 0, ((j:ℝ)⁻¹)^p) :=
      reducedResidue_pMoment_le d s c hs hc p hp
    _ ≤ 2*(d:ℝ)*(s:ℝ)^p*(∑' j : ℕ, (j:ℝ)^(-p)) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hfactor
      (tsum_nonneg fun j => Real.rpow_nonneg (Nat.cast_nonneg _) _)

#print axioms reducedResidue_pMoment_uniform
#print axioms residue_fiber_card_bound
#print axioms nonzeroResidueSum_le
#print axioms circularResiduePowerSum_le
#print axioms reducedResidue_pMoment_le
end SineGeneralP
