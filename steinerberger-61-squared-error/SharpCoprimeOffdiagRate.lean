/- SPDX-License-Identifier: MIT -/
import SharpMeshHalfRate
import SharpMeshReflection
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set intervalIntegral Finset
namespace SineSharpLower
open Stein61 Stein61Rate SineSquareTail

/-- Global true coprime fixed-pair cancellation: uniform bounded
Lipschitz residual tests vanishing at the common root give O(1/n). -/
theorem coprime_actual_offdiag_rate (a b : ℕ) (ha : 0<a) (hb : 0<b) (hab : a≠b) (hc : a.Coprime b)
    (G : ℝ) (hG : 0≤G) (L : NNReal) :
    ∃ K : ℝ, 0≤K ∧ ∀ (ψ : ℝ→ℝ) (_hψ : LipschitzWith L ψ)
      (_hp : Function.Periodic ψ 1) (_hroot : ψ 0=0) (_hψval : ∀ x, |ψ x|≤G) (n : ℕ)
      (_hn : 2≤n) (_hnD : 2*a*b≤n),
      |(n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*cosTailError n ((a:ℝ)*x)*cosTailError n ((b:ℝ)*x))|≤K/(n:ℝ) := by
  obtain ⟨K,hK,hKbound⟩ := coprime_halfmesh_rate a b ha hb hab hc G hG L
  let D := a*b
  let r (j : ℕ) := (j:ℝ)/((a:ℝ)*b)
  let P := 1/(2*(a:ℝ)*b)
  let mid (j : ℕ) := r j+P
  have hD : (0:ℝ)<(a:ℝ)*b := by positivity
  have hP : 0<P := by positivity
  refine ⟨(D:ℝ)*(2*K),by positivity,?_⟩
  intro ψ hψ hp hroot hψval n hn hnD
  let F := fun x : ℝ=>ψ x*cosTailError n ((a:ℝ)*x)*cosTailError n ((b:ℝ)*x)
  have hFi (u v : ℝ) : IntervalIntegrable F volume u v := by
    have h := actualTailPair_test_integrable n a b hn ha hb ψ hψ.continuous.measurable G hψval u v
    convert h using 1
    funext x
    unfold F actualTailPair
    ring
  have hleft (j : ℕ) (hj : j<D) : |(n:ℝ)*(∫ x in r j..mid j,F x)|≤K/(n:ℝ) :=
    hKbound ψ hψ hroot hψval n j hn hnD hj
  let R := fun x : ℝ=>ψ (1-x)
  have hR0 : R 0=0 := by
    have h := hp 0
    simpa [R,hroot] using h
  have hright (j : ℕ) (hj : j<D) : |(n:ℝ)*(∫ x in mid j..r (j+1),F x)|≤K/(n:ℝ) := by
    let k := D-(j+1)
    have hk : k<D := by dsimp [k]; omega
    have hkj : k+(j+1)=D := by dsimp [k]; omega
    have hkr : 1-r (j+1)=r k := by
      unfold r
      have hh : (k:ℝ)+((j:ℝ)+1)=(a:ℝ)*b := by
        exact_mod_cast (show k+(j+1)=a*b from hkj)
      push_cast
      field_simp
      linarith
    have hkm : 1-mid j=mid k := by
      unfold mid P r
      have hh : (k:ℝ)+((j:ℝ)+1)=(a:ℝ)*b := by
        exact_mod_cast (show k+(j+1)=a*b from hkj)
      field_simp
      linarith
    have h := pair_test_reflect_integral ψ n a b (r k) (mid k)
    have hA : 1-mid k=mid j := by linarith
    have hB : 1-r k=r (j+1) := by linarith
    rw [hA,hB] at h
    change |(n:ℝ)*(∫ x in mid j..r (j+1),ψ x*cosTailError n ((a:ℝ)*x)*cosTailError n ((b:ℝ)*x))|≤_
    rw [← h]
    exact hKbound R (reflected_test_lipschitz ψ L hψ) hR0 (fun x=>hψval _) n k hn hnD hk
  have hcell (j : ℕ) (hj : j<D) :
      |(n:ℝ)*(∫ x in r j..r (j+1),F x)|≤2*K/(n:ℝ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hFi (r j) (mid j)) (hFi (mid j) (r (j+1))),mul_add]
    exact (abs_add_le _ _).trans ((add_le_add (hleft j hj) (hright j hj)).trans_eq (by ring))
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f:=F) (a:=r) (n:=D)
    (fun j _=>hFi (r j) (r (j+1)))
  have hr0 : r 0=0 := by simp [r]
  have hrD : r D=1 := by unfold r D; push_cast; exact div_self hD.ne'
  rw [hr0,hrD] at hsum
  change |(n:ℝ)*(∫ x in (0:ℝ)..1,F x)|≤_
  rw [← hsum,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j∈Finset.range D, 2*K/(n:ℝ) :=
      Finset.sum_le_sum fun j hj=>hcell j (Finset.mem_range.mp hj)
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring

#print axioms coprime_actual_offdiag_rate
end SineSharpLower
