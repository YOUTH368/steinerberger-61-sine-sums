/- SPDX-License-Identifier: MIT -/
import QuarticCanonicalGridMomentGap
import QuarticCompatibleResidues
import Mathlib.Data.Nat.Totient
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
open scoped BigOperators
namespace SineResonance
open SineSquareTail SingleModeSuperquadratic Stein61Rate QuarticProfiniteTransfer

def gridReducedNumer (Q h : ℕ) : ℕ := h/Nat.gcd Q h

def gridDenom (Q : ℕ) (r : ℝ) : ℕ := gridReducedDenom Q (gridRootIndex Q r)
def gridNumer (Q : ℕ) (r : ℝ) : ℕ := gridReducedNumer Q (gridRootIndex Q r)

theorem gridDenom_pos (Q : ℕ) (hQ : 0<Q) (r : ℝ) :
    0<gridDenom Q r := gridReducedDenom_pos Q _ hQ

theorem gridReducedNumer_coprime (Q h : ℕ) (hQ : 0<Q) :
    Nat.Coprime (gridReducedDenom Q h) (gridReducedNumer Q h) :=
  Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left h hQ)

theorem gridDenomNumer_coprime (Q : ℕ) (hQ : 0<Q) (r : ℝ) :
    Nat.Coprime (gridDenom Q r) (gridNumer Q r) :=
  gridReducedNumer_coprime Q _ hQ

theorem gridReducedDenom_dvd (Q h : ℕ) :
    gridReducedDenom Q h ∣ Q := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

theorem gridReducedNumer_lt (Q h : ℕ) (hQ:0<Q) (hh:h<Q) :
    gridReducedNumer Q h < gridReducedDenom Q h := by
  let g := Nat.gcd Q h
  have hg : 0<g := Nat.gcd_pos_of_pos_left h hQ
  have h₁ : (Q/g)*g=Q := Nat.div_mul_cancel (Nat.gcd_dvd_left Q h)
  have h₂ : (h/g)*g=h := Nat.div_mul_cancel (Nat.gcd_dvd_right Q h)
  change h/g<Q/g
  by_contra hn
  have hw := Nat.mul_le_mul_right g (le_of_not_gt hn)
  rw [h₁,h₂] at hw
  omega

theorem gridCenter_reduced (Q h : ℕ) (hQ:0<Q) :
    rationalCenter Q h = (gridReducedNumer Q h:ℝ)/(gridReducedDenom Q h:ℝ) := by
  let g := Nat.gcd Q h
  have hg : 0<g := Nat.gcd_pos_of_pos_left h hQ
  have hgR : (g:ℝ)≠0 := by exact_mod_cast hg.ne'
  have h₁ : (Q/g)*g=Q := Nat.div_mul_cancel (Nat.gcd_dvd_left Q h)
  have h₂ : (h/g)*g=h := Nat.div_mul_cancel (Nat.gcd_dvd_right Q h)
  have hq : (0:ℝ)<(gridReducedDenom Q h:ℝ) := by exact_mod_cast gridReducedDenom_pos Q h hQ
  unfold rationalCenter
  change (h:ℝ)/(Q:ℝ) = ((h/g:ℕ):ℝ)/((Q/g:ℕ):ℝ)
  have h₁R : ((Q/g:ℕ):ℝ)*(g:ℝ)=Q := by exact_mod_cast h₁
  have h₂R : ((h/g:ℕ):ℝ)*(g:ℝ)=h := by exact_mod_cast h₂
  rw [←h₁R,←h₂R]
  rw [mul_div_mul_right _ _ hgR]

theorem gridFraction_mem_and_den (Q q a : ℕ) (hQ:0<Q) (hq:0<q)
    (hd:q∣Q) (ha:a<q) (hc:Nat.Coprime q a) :
    (a:ℝ)/(q:ℝ)∈rationalGrid Q ∧
      gridDenom Q ((a:ℝ)/(q:ℝ))=q ∧ gridNumer Q ((a:ℝ)/(q:ℝ))=a := by
  let d := Q/q
  have hd0 : 0<d := Nat.div_pos (Nat.le_of_dvd hQ hd) hq
  have hQd : d*q=Q := Nat.div_mul_cancel hd
  have hdR : (d:ℝ)≠0 := by exact_mod_cast hd0.ne'
  have hQdR : (d:ℝ)*(q:ℝ)=Q := by exact_mod_cast hQd
  have hi : d*a<Q := by
    rw [←hQd]
    exact Nat.mul_lt_mul_of_pos_left ha hd0
  have he : rationalCenter Q (d*a) = (a:ℝ)/(q:ℝ) := by
    unfold rationalCenter
    rw [Nat.cast_mul,←hQdR,mul_div_mul_left _ _ hdR]
  have hroot : gridRootIndex Q ((a:ℝ)/(q:ℝ))=d*a := by
    rw [←he,gridRootIndex_center Q _ hQ]
  refine ⟨(rationalGrid_mem Q _).2 ⟨d*a,hi,he⟩,?_⟩
  unfold gridDenom gridNumer
  rw [hroot]
  unfold gridReducedDenom gridReducedNumer
  rw [←hQd,Nat.gcd_mul_left,hc.gcd_eq_one,mul_one,Nat.mul_div_cancel_left _ hd0,Nat.mul_div_cancel_left _ hd0]
  exact ⟨rfl,rfl⟩

theorem grid_zero_mem_and_den (Q : ℕ) (hQ:0<Q) :
    (0:ℝ)∈rationalGrid Q ∧ gridDenom Q 0=1 ∧ gridNumer Q 0=0 := by
  simpa using gridFraction_mem_and_den Q 1 0 hQ (by decide) (one_dvd _) (by decide) (by decide)

theorem grid_half_mem_and_den (Q : ℕ) (hQ:0<Q) (hd:2∣Q) :
    (1/2:ℝ)∈rationalGrid Q ∧ gridDenom Q (1/2)=2 ∧ gridNumer Q (1/2)=1 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using gridFraction_mem_and_den Q 2 1 hQ (by decide) hd (by decide) (by decide)

theorem grid_third_mem_and_den (Q : ℕ) (hQ:0<Q) (hd:3∣Q) :
    (1/3:ℝ)∈rationalGrid Q ∧ gridDenom Q (1/3)=3 ∧ gridNumer Q (1/3)=1 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using gridFraction_mem_and_den Q 3 1 hQ (by decide) hd (by decide) (by decide)

theorem grid_two_thirds_mem_and_den (Q : ℕ) (hQ:0<Q) (hd:3∣Q) :
    (2/3:ℝ)∈rationalGrid Q ∧ gridDenom Q (2/3)=3 ∧ gridNumer Q (2/3)=2 := by
  simpa only [Nat.cast_ofNat] using gridFraction_mem_and_den Q 3 2 hQ (by decide) hd (by decide) (by decide)

theorem gridDenom_eq_one_iff_zero (Q : ℕ) (hQ:0<Q) (r : ℝ) (hr:r∈rationalGrid Q) :
    gridDenom Q r=1 ↔ r=0 := by
  constructor
  · intro hk
    obtain ⟨h,hh,rfl⟩ := (rationalGrid_mem Q r).1 hr
    unfold gridDenom at hk
    rw [gridRootIndex_center Q h hQ] at hk
    have ha := gridReducedNumer_lt Q h hQ hh
    rw [hk] at ha
    have ha0 : gridReducedNumer Q h=0 := by omega
    rw [gridCenter_reduced Q h hQ,ha0,hk]
    norm_num
  · rintro rfl
    exact (grid_zero_mem_and_den Q hQ).2.1

theorem gridReducedDenom_eq_iff_gcd (Q h q : ℕ) (hQ:0<Q) (hq:0<q) (hd:q∣Q) :
    gridReducedDenom Q h=q ↔ Nat.gcd Q h=Q/q := by
  let g := Nat.gcd Q h
  have hg : 0<g := Nat.gcd_pos_of_pos_left h hQ
  have hp : (Q/g)*g=Q := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hq' : (Q/q)*q=Q := Nat.div_mul_cancel hd
  change Q/g=q ↔ g=Q/q
  constructor
  · intro he
    rw [he] at hp
    exact Nat.mul_right_cancel hq (by rw [mul_comm g q,hp,hq'])
  · intro he
    rw [he] at hp
    apply Nat.mul_right_cancel (Nat.div_pos (Nat.le_of_dvd hQ hd) hq)
    rw [he,hp,mul_comm q (Q/q),hq']

theorem gridReducedDenom_range_card (Q q : ℕ) (hQ:0<Q) (hq:0<q) (hd:q∣Q) :
    ((range Q).filter (fun h=>gridReducedDenom Q h=q)).card=Nat.totient q := by
  have he : (range Q).filter (fun h=>gridReducedDenom Q h=q) =
      (range Q).filter (fun h=>Nat.gcd Q h=Q/q) := by
    ext h
    simp only [mem_filter,gridReducedDenom_eq_iff_gcd Q h q hQ hq hd]
  have hdiv := Nat.div_dvd_of_dvd hd
  have hQq : Q/q*q=Q := Nat.div_mul_cancel hd
  have hD : Q/(Q/q)=q := by
    apply (Nat.div_eq_iff_eq_mul_right (Nat.div_pos (Nat.le_of_dvd hQ hd) hq) hdiv).2
    exact hQq.symm
  rw [he,←Nat.totient_div_of_dvd hdiv,hD]

theorem rationalCenter_injective (Q : ℕ) (hQ:0<Q) :
    Function.Injective (rationalCenter Q) := by
  intro h₁ h₂ he
  unfold rationalCenter at he
  have hqR : (Q:ℝ)≠0 := by exact_mod_cast hQ.ne'
  have h := (div_left_inj' hqR).mp he
  exact_mod_cast h

theorem gridDenom_sum_canonical (M : ℕ) (F : ℕ→ℝ) (hzero : ∀ q>M,F q=0) :
    (∑ r∈rationalGrid (modulus M),F (gridDenom (modulus M) r)) =
      ∑ q∈Finset.Icc 1 M,(Nat.totient q:ℝ)*F q := by
  let Q := modulus M
  have hQ : 0<Q := modulus_pos M
  change ∑ r∈rationalGrid Q,F (gridDenom Q r) = _
  unfold rationalGrid
  rw [Finset.sum_image (fun a _ b _ h=>rationalCenter_injective Q hQ h)]
  unfold gridDenom
  simp_rw [gridRootIndex_center Q _ hQ]
  rw [←Finset.sum_subset (s₁:=(range Q).filter (fun h=> gridReducedDenom Q h ∈ Finset.Icc 1 M))
      (Finset.filter_subset _ _) (f:=fun h=>F (gridReducedDenom Q h))]
  · rw [←Finset.sum_fiberwise_eq_sum_filter (range Q) (Finset.Icc 1 M) (gridReducedDenom Q) (fun h=>F (gridReducedDenom Q h))]
    apply Finset.sum_congr rfl
    intro q hq
    have hq' := mem_Icc.mp hq
    have hd : q∣Q := (Nat.dvd_factorial (by omega) hq'.2).trans (Nat.dvd_mul_left _ _)
    have hconst : (∑ h∈(range Q).filter (fun h=>gridReducedDenom Q h=q),F (gridReducedDenom Q h)) =
        ∑ _h∈(range Q).filter (fun h=>gridReducedDenom Q h=q),F q := by
      apply Finset.sum_congr rfl
      intro h hh
      rw [(mem_filter.mp hh).2]
    rw [hconst,Finset.sum_const,nsmul_eq_mul,gridReducedDenom_range_card Q q hQ (by omega) hd]
  · intro h _ hh
    have hp := gridReducedDenom_pos Q h hQ
    have hz : M<gridReducedDenom Q h := by
      by_contra hn
      exact hh (mem_filter.mpr ⟨by assumption,mem_Icc.mpr ⟨by omega,le_of_not_gt hn⟩⟩)
    exact hzero _ hz

#print axioms gridFraction_mem_and_den
#print axioms gridDenom_eq_one_iff_zero
#print axioms gridReducedDenom_range_card
#print axioms gridDenom_sum_canonical
end SineResonance
