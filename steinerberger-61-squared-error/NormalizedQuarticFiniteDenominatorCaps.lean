/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticTailRational
import QuarticFiniteDenominatorCounting
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped BigOperators Topology
namespace SineResonance
open QuarticProfiniteTransfer NormalizedQuarticGap

theorem finiteDenominatorAggregate_le (b : ℕ→ℝ) (N M : ℕ)
    (hb : ∀q≥N,0≤b q)
    (hs : Summable (fun k : ℕ => (Nat.totient (k+N):ℝ)*b (k+N))) :
    (∑ q∈Finset.Icc N M, (Nat.totient q:ℝ)*b q)≤denominatorAggregate b N := by
  have he : (∑ q∈Finset.Icc N M, (Nat.totient q:ℝ)*b q)=
      ∑ k∈range (M+1-N),(Nat.totient (k+N):ℝ)*b (k+N) := by
    apply Finset.sum_bij (fun q _=>q-N)
    · intro q hq
      have hq' := mem_Icc.mp hq
      exact mem_range.mpr (by omega)
    · intro a ha c hc h
      have ha' := mem_Icc.mp ha
      have hc' := mem_Icc.mp hc
      omega
    · intro k hk
      have hk' := mem_range.mp hk
      exact ⟨k+N,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro q hq
      rw [Nat.sub_add_cancel (mem_Icc.mp hq).1]
  rw [he]
  exact hs.sum_le_tsum _ (fun k _=>mul_nonneg (by positivity) (hb _ (by omega)))

theorem finiteGridDenomTail_le (b : ℕ→ℝ) (N M : ℕ) (hN:1≤N)
    (hzero : ∀q>M,b q=0) (hb : ∀q≥N,0≤b q)
    (hs : Summable (fun k : ℕ => (Nat.totient (k+N):ℝ)*b (k+N))) :
    (∑ r∈(rationalGrid (modulus M)).filter (fun r=>N≤gridDenom (modulus M) r),
      b (gridDenom (modulus M) r))≤denominatorAggregate b N := by
  classical
  rw [Finset.sum_filter]
  let F : ℕ→ℝ := fun q=> if N≤q then b q else 0
  have hF : ∀q>M,F q=0 := by
    intro q hq
    simp [F,hzero q hq]
  change (∑ r∈rationalGrid (modulus M), F (gridDenom (modulus M) r))≤_
  rw [gridDenom_sum_canonical M F hF]
  have he : (∑ q∈Finset.Icc 1 M,(Nat.totient q:ℝ)*F q) =
      ∑ q∈Finset.Icc N M,(Nat.totient q:ℝ)*b q := by
    unfold F
    simp_rw [mul_ite,mul_zero]
    rw [←Finset.sum_filter]
    have hfilter : (Finset.Icc 1 M).filter (fun q=>N≤q)=Finset.Icc N M := by
      ext q
      simp only [Finset.mem_filter,Finset.mem_Icc]
      omega
    rw [hfilter]
  rw [he]
  exact finiteDenominatorAggregate_le b N M hb hs

theorem finiteGridDenomBbar (b : ℕ→ℝ) (M : ℕ)
    (hz : ∀q>M,b q=0) (hb : ∀q≥2,0≤b q)
    (hup : ∀q≥2,b q≤(27/10)*(qWeightMass q)^3/(q:ℝ)) :
    (∑ r∈(rationalGrid (modulus M)).filter (fun r=>2≤gridDenom (modulus M) r),
      b (gridDenom (modulus M) r))≤Bbar := by
  have h:=denominator_Bbar b hb hup
  exact (finiteGridDenomTail_le b 2 M (by decide) hz hb h.1).trans h.2

theorem finiteGridDenomTbar (b : ℕ→ℝ) (M : ℕ)
    (hz : ∀q>M,b q=0) (hb : ∀q≥7,0≤b q)
    (hup : ∀q≥7,b q≤(27/10)*(qWeightMass q)^3/(q:ℝ)) :
    (∑ r∈(rationalGrid (modulus M)).filter (fun r=>7≤gridDenom (modulus M) r),
      b (gridDenom (modulus M) r))≤Tbar := by
  have h:=denominator_Tbar b hb hup
  exact (finiteGridDenomTail_le b 7 M (by decide) hz hb h.1).trans h.2

theorem finiteGridDenomObar (b : ℕ→ℝ) (M : ℕ)
    (hz : ∀q>M,b q=0) (hb : ∀q≥2,0≤b q)
    (hup : ∀q≥2,b q≤(13/2)*(qWeightMass q)^4/(q:ℝ)) :
    (∑ r∈(rationalGrid (modulus M)).filter (fun r=>2≤gridDenom (modulus M) r),
      b (gridDenom (modulus M) r))≤Obar := by
  have h:=denominator_Obar b hb hup
  exact (finiteGridDenomTail_le b 2 M (by decide) hz hb h.1).trans h.2
#print axioms finiteDenominatorAggregate_le
#print axioms finiteGridDenomTail_le
#print axioms finiteGridDenomBbar
#print axioms finiteGridDenomTbar
#print axioms finiteGridDenomObar
end SineResonance
