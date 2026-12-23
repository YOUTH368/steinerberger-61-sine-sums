/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Tactic

set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
namespace SineSquareTail

/-- A finite mixed arithmetic moment of the Fourier covariance majorant.
The frequency pair indices are shifted by one, so that both are positive. -/
def gcdMomentTerm (θ : ℝ) (z : ℕ × ℕ) : ℝ :=
  ((z.1+1).gcd (z.2+1):ℝ) *
    ((z.1+1:ℕ):ℝ)^(θ-5/2) * ((z.2+1:ℕ):ℝ)^(θ-5/2)

private theorem summable_prod_mul {α β : Type*} {f : α→ℝ} {g : β→ℝ}
    (hf : Summable f) (hg : Summable g)
    (hf0 : ∀ a,0≤f a) (hg0 : ∀ b,0≤g b) :
    Summable (fun z : α×β => f z.1 * g z.2) := by
  apply (summable_prod_of_nonneg (fun z => mul_nonneg (hf0 z.1) (hg0 z.2))).2
  refine ⟨fun a => hg.mul_left (f a),?_⟩
  simp_rw [tsum_mul_left]
  exact hf.mul_right _

/-- Summing over common divisors and dropping coprimality yields a
convergent triple product of power series for every θ<3/2. -/
theorem gcdMoment_summable {θ : ℝ} (hθ : θ<3/2) :
    Summable (gcdMomentTerm θ) := by
  let e := θ-5/2
  let s := 2*θ-4
  have hs : s < -1 := by dsimp [s]; linarith
  have he : e < -1 := by dsimp [e]; linarith
  have h1 : Summable (fun d : ℕ => (d:ℝ)^s) := Real.summable_nat_rpow.mpr hs
  have h2 : Summable (fun a : ℕ => (a:ℝ)^e) := Real.summable_nat_rpow.mpr he
  have hprod : Summable (fun z : ℕ×ℕ => (z.1:ℝ)^e*(z.2:ℝ)^e) :=
    summable_prod_mul (f:=fun a : ℕ => (a:ℝ)^e) (g:=fun b : ℕ => (b:ℝ)^e) h2 h2 (fun a => Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun a => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have htri : Summable (fun z : ℕ×(ℕ×ℕ) => (z.1:ℝ)^s*((z.2.1:ℝ)^e*(z.2.2:ℝ)^e)) :=
    summable_prod_mul (f:=fun d : ℕ => (d:ℝ)^s) (g:=fun z : ℕ×ℕ => (z.1:ℝ)^e*(z.2:ℝ)^e) h1 hprod (fun d => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (fun z => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  let i (z : ℕ×ℕ) : ℕ×(ℕ×ℕ) :=
    let d := (z.1+1).gcd (z.2+1)
    (d, (z.1+1)/d, (z.2+1)/d)
  have hrec1 (z : ℕ×ℕ) : (i z).2.1*(i z).1=z.1+1 := by
    unfold i
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hrec2 (z : ℕ×ℕ) : (i z).2.2*(i z).1=z.2+1 := by
    unfold i
    exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hi : Function.Injective i := by
    intro a b h
    have hL := congrArg (fun x : ℕ×(ℕ×ℕ) => x.2.1*x.1) h
    have hR := congrArg (fun x : ℕ×(ℕ×ℕ) => x.2.2*x.1) h
    change (i a).2.1*(i a).1=(i b).2.1*(i b).1 at hL
    change (i a).2.2*(i a).1=(i b).2.2*(i b).1 at hR
    rw [hrec1,hrec1] at hL
    rw [hrec2,hrec2] at hR
    exact Prod.ext (by omega) (by omega)
  have h := htri.comp_injective hi
  have hident : (fun z : ℕ×ℕ => ((i z).1:ℝ)^s*
      (((i z).2.1:ℝ)^e*((i z).2.2:ℝ)^e)) = gcdMomentTerm θ := by
    funext z
    have hA : ((z.1+1:ℕ):ℝ)=((i z).2.1:ℝ)*((i z).1:ℝ) := by exact_mod_cast (hrec1 z).symm
    have hB : ((z.2+1:ℕ):ℝ)=((i z).2.2:ℝ)*((i z).1:ℝ) := by exact_mod_cast (hrec2 z).symm
    have hd : 0<((i z).1:ℝ) := by
      have hd' : 0<(i z).1 := by
        by_contra! hh
        have hh0 : (i z).1=0 := by omega
        have hrec := hrec1 z
        rw [hh0,mul_zero] at hrec
        omega
      exact_mod_cast hd'
    have hda : 0≤((i z).2.1:ℝ) := Nat.cast_nonneg _
    have hdb : 0≤((i z).2.2:ℝ) := Nat.cast_nonneg _
    unfold gcdMomentTerm
    change ((i z).1:ℝ)^s*(((i z).2.1:ℝ)^e*((i z).2.2:ℝ)^e) =
      ((i z).1:ℝ)*((z.1+1:ℕ):ℝ)^e*((z.2+1:ℕ):ℝ)^e
    rw [hA,hB,Real.mul_rpow hda hd.le,Real.mul_rpow hdb hd.le]
    rw [show s=1+e+e by unfold s e; ring,Real.rpow_add hd,Real.rpow_add hd,Real.rpow_one]
    ring
  change Summable (fun z : ℕ×ℕ => ((i z).1:ℝ)^s*
      (((i z).2.1:ℝ)^e*((i z).2.2:ℝ)^e)) at h
  rwa [hident] at h

def gcdCovarianceMajorant (z : ℕ×ℕ) : ℝ :=
  ((z.1+1).gcd (z.2+1):ℝ) * ((z.1+1:ℕ):ℝ)^(-2:ℝ) *
    ((z.2+1:ℕ):ℝ)^(-2:ℝ) * ((max (z.1+1) (z.2+1):ℕ):ℝ)^(-1:ℝ)

theorem gcdCovarianceMajorant_nonneg (z : ℕ×ℕ) :
    0≤gcdCovarianceMajorant z := by unfold gcdCovarianceMajorant; positivity

theorem gcdMomentTerm_nonneg (θ : ℝ) (z : ℕ×ℕ) :
    0≤gcdMomentTerm θ z := by unfold gcdMomentTerm; positivity

/-- Pointwise comparison on two high frequencies, exploiting sqrt(m*l)≤max(m,l). -/
theorem gcdCovarianceMajorant_le_moment (M : ℕ) (hM : 0<M) (θ : ℝ)
    (hθ : 0≤θ) (z : ℕ×ℕ) (hm : M<z.1+1) (hl : M<z.2+1) :
    gcdCovarianceMajorant z ≤ (M:ℝ)^(-2*θ)*gcdMomentTerm θ z := by
  let m : ℝ := ((z.1+1:ℕ):ℝ)
  let l : ℝ := ((z.2+1:ℕ):ℝ)
  let D : ℝ := ((z.1+1).gcd (z.2+1):ℝ)
  let A : ℝ := ((max (z.1+1) (z.2+1):ℕ):ℝ)
  have hm0 : 0<m := by positivity
  have hl0 : 0<l := by positivity
  have hD0 : 0≤D := by positivity
  have hmA : m≤A := by dsimp [m,A]; exact_mod_cast (le_max_left (z.1+1) (z.2+1))
  have hlA : l≤A := by dsimp [l,A]; exact_mod_cast (le_max_right (z.1+1) (z.2+1))
  have hA0 : 0<A := hm0.trans_le hmA
  have hM0 : 0<(M:ℝ) := by exact_mod_cast hM
  have hMm : (M:ℝ)≤m := by dsimp [m]; exact_mod_cast hm.le
  have hMl : (M:ℝ)≤l := by dsimp [l]; exact_mod_cast hl.le
  have hhalf : A^(-1:ℝ)≤m^(-1/2:ℝ)*l^(-1/2:ℝ) := by
    calc
      _ = A^((-1/2:ℝ)+(-1/2)) := by congr 1; ring
      _ = A^(-1/2:ℝ)*A^(-1/2:ℝ) := Real.rpow_add hA0 _ _
      _ ≤ _ := mul_le_mul (Real.rpow_le_rpow_of_nonpos (z:=(-1/2:ℝ)) hm0 hmA (by norm_num))
        (Real.rpow_le_rpow_of_nonpos (z:=(-1/2:ℝ)) hl0 hlA (by norm_num))
        (Real.rpow_nonneg hA0.le _) (Real.rpow_nonneg hm0.le _)
  have hpow : m^(-θ)*l^(-θ)≤(M:ℝ)^(-2*θ) := by
    rw [show -2*θ=(-θ)+(-θ) by ring,Real.rpow_add hM0]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hM0 hMm (by linarith))
      (Real.rpow_le_rpow_of_nonpos hM0 hMl (by linarith))
      (Real.rpow_nonneg hl0.le _) (Real.rpow_nonneg hM0.le _)
  change D*m^(-2:ℝ)*l^(-2:ℝ)*A^(-1:ℝ) ≤
    (M:ℝ)^(-2*θ)*(D*m^(θ-5/2)*l^(θ-5/2))
  calc
    _ ≤ D*m^(-2:ℝ)*l^(-2:ℝ)*(m^(-1/2:ℝ)*l^(-1/2:ℝ)) :=
      mul_le_mul_of_nonneg_left hhalf (by positivity)
    _ = D*m^(-5/2:ℝ)*l^(-5/2:ℝ) := by
      rw [show (-5/2:ℝ)=(-2)+(-1/2) by ring,Real.rpow_add hm0,Real.rpow_add hl0]
      ring
    _ = (m^(-θ)*l^(-θ))*(D*m^(θ-5/2)*l^(θ-5/2)) := by
      rw [show (-5/2:ℝ)=(-θ)+(θ-5/2) by ring,Real.rpow_add hm0,Real.rpow_add hl0]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by positivity)

/-- The double covariance majorant beyond M has O(M^(-2θ)) mass, every fixed
0≤θ<3/2, with an explicit convergent arithmetic-series constant. -/
theorem gcdCovarianceTail_bound (M : ℕ) (hM : 0<M) (θ : ℝ) (hθ : 0≤θ) (hθ1 : θ<3/2) :
    let f := fun z : ℕ×ℕ => if M<z.1+1 ∧ M<z.2+1 then gcdCovarianceMajorant z else 0
    Summable f ∧ (∑' z,f z) ≤ (M:ℝ)^(-2*θ)*(∑' z,gcdMomentTerm θ z) := by
  dsimp only
  let f : ℕ×ℕ→ℝ := fun z => if M<z.1+1 ∧ M<z.2+1 then gcdCovarianceMajorant z else 0
  have hg := (gcdMoment_summable hθ1).mul_left ((M:ℝ)^(-2*θ))
  have hf0 : ∀ z,0≤f z := by
    intro z
    unfold f
    split
    · exact gcdCovarianceMajorant_nonneg z
    · exact le_rfl
  have hfg : ∀ z,f z≤(M:ℝ)^(-2*θ)*gcdMomentTerm θ z := by
    intro z
    unfold f
    split
    next h => exact gcdCovarianceMajorant_le_moment M hM θ hθ z h.1 h.2
    next _ => exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (gcdMomentTerm_nonneg θ z)
  have hf : Summable f := hg.of_nonneg_of_le hf0 hfg
  refine ⟨hf,?_⟩
  exact (hf.tsum_le_tsum hfg hg).trans_eq (tsum_mul_left)

#print axioms gcdMoment_summable
#print axioms gcdCovarianceMajorant_le_moment
#print axioms gcdCovarianceTail_bound
end SineSquareTail
