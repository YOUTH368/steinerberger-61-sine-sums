/- SPDX-License-Identifier: MIT -/
import SharpOffdiagNoncommonAC
import SharpDiagonalLimitFullJoined
import SharpCommonCellOffdiagJoined
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set intervalIntegral
namespace SineSharpLower
open Stein61 Stein61Rate SineSquareTail

/-- On a one-sided interval near a simple root (or away from all roots),
the two-sine reciprocal amplitude satisfies a uniform oscillatory bound. -/
theorem oscillatory_noncommon_lead_den (ψ : ℝ→ℝ) (L : NNReal)
    (p q P Q r u v ω φ G : ℝ)
    (hp : 0≤p) (hq : 0≤q) (hP : 0<P) (hQ : 0<Q)
    (hu : r<u) (huv : u≤v) (hv : v-r≤1) (hω : ω≠0) (hG : 0≤G)
    (hψ : LipschitzWith L ψ) (hψval : ∀ x∈Icc u v, |ψ x|≤G)
    (hs : ∀ x∈Icc u v, P*(x-r)≤|Real.sin (p*x)| ∧ Q≤|Real.sin (q*x)|) :
    |∫ x in u..v, (ψ x*leadDen p q x)*Real.cos (ω*x+φ)|≤
      2*(G*(1/(P*Q))+(L:ℝ)*(1/(P*Q))+G*(p/(P^2*Q)+q/(P*Q^2)))/(|ω| *(u-r)) := by
  let f := leadDen p q
  have hD (x : ℝ) (hx : x∈Icc u v) : DifferentiableAt ℝ f x := by
    apply HasDerivAt.differentiableAt
    have h := hs x hx
    exact leadDen_hasDerivAt p q x
      (abs_pos.mp ((mul_pos hP (sub_pos.mpr (hu.trans_le hx.1))).trans_le h.1))
      (abs_pos.mp (hQ.trans_le h.2))
  have hAc : AbsolutelyContinuousOnInterval f u v := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    rw [uIcc_of_le huv]
    unfold f leadDen
    exact (by fun_prop : ContDiffOn ℝ 1 (fun x : ℝ=>Real.sin (p*x)*Real.sin (q*x)) (Icc u v)).inv
      (fun x hx=>mul_ne_zero
        (abs_pos.mp ((mul_pos hP (sub_pos.mpr (hu.trans_le hx.1))).trans_le (hs x hx).1))
        (abs_pos.mp (hQ.trans_le (hs x hx).2)))
  have hb (x : ℝ) (hx : x∈Icc u v) := leadDen_noncommon_bounds p q P Q x (x-r) hp hq hP hQ
    (sub_pos.mpr (hu.trans_le hx.1)) (by linarith [hx.2]) (hs x hx).1 (hs x hx).2
  exact oscillatory_noncommon_root_test ψ f L r u v ω φ (1/(P*Q)) (p/(P^2*Q)+q/(P*Q^2)) G
    hu huv hv hω (by positivity) (by positivity) hG hψ hψval hAc
    (fun x hx=>(hb x hx).1) (Eventually.of_forall fun x hx=>(hb x (Ioc_subset_Icc_self hx)).2)



/-- The actual leading sine-product over a simple-root interval with the
other sine uniformly nonzero. Coefficients are uniform in the test. -/
theorem noncommon_lead_product_bound (ψ : ℝ→ℝ) (L : NNReal)
    (n a b : ℕ) (ha : 0<a) (hb : 0<b) (hab : a≠b)
    (P Q r u v G : ℝ) (hP : 0<P) (hQ : 0<Q)
    (hu : r<u) (huv : u≤v) (hv : v-r≤1) (hG : 0≤G)
    (hψ : LipschitzWith L ψ) (hψval : ∀ x∈Icc u v, |ψ x|≤G)
    (hs : ∀ x∈Icc u v, P*(x-r)≤|Real.sin (Real.pi*(a:ℝ)*x)| ∧ Q≤|Real.sin (Real.pi*(b:ℝ)*x)|) :
    let A := G*(1/(P*Q))+(L:ℝ)*(1/(P*Q))+G*(Real.pi*(a:ℝ)/(P^2*Q)+Real.pi*(b:ℝ)/(P*Q^2))
    let N := (2*(n:ℝ)+1)*Real.pi
    |(n:ℝ)*(∫ x in u..v, ψ x*scalarLead n ((a:ℝ)*x)*scalarLead n ((b:ℝ)*x))| ≤
      (n:ℝ)*abelW n^2/8*(2*A/(|N*((a:ℝ)-b)| *(u-r))+2*A/(|N*((a:ℝ)+b)| *(u-r))) := by
  dsimp only
  let p := Real.pi*(a:ℝ)
  let q := Real.pi*(b:ℝ)
  let N := (2*(n:ℝ)+1)*Real.pi
  let W := abelW n
  let A := G*(1/(P*Q))+(L:ℝ)*(1/(P*Q))+G*(p/(P^2*Q)+q/(P*Q^2))
  let K := fun x : ℝ=>ψ x*leadDen p q x
  let R := fun x : ℝ=>K x*Real.cos (N*((a:ℝ)-b)*x)
  let S := fun x : ℝ=>K x*Real.cos (N*((a:ℝ)+b)*x)
  have hN : 0<N := by dsimp [N]; positivity
  have hωm : N*((a:ℝ)-b)≠0 := by
    apply mul_ne_zero hN.ne'
    exact sub_ne_zero.mpr (by exact_mod_cast hab)
  have hωp : N*((a:ℝ)+b)≠0 := mul_ne_zero hN.ne' (by positivity)
  have hR := oscillatory_noncommon_lead_den ψ L p q P Q r u v (N*((a:ℝ)-b)) 0 G
    (by dsimp [p]; positivity) (by dsimp [q]; positivity) hP hQ hu huv hv hωm hG hψ hψval hs
  have hS := oscillatory_noncommon_lead_den ψ L p q P Q r u v (N*((a:ℝ)+b)) 0 G
    (by dsimp [p]; positivity) (by dsimp [q]; positivity) hP hQ hu huv hv hωp hG hψ hψval hs
  simp only [add_zero] at hR hS
  have hK : ContinuousOn K (Icc u v) := by
    unfold K leadDen
    apply hψ.continuous.continuousOn.mul
    exact (by fun_prop : ContinuousOn (fun x : ℝ=>Real.sin (p*x)*Real.sin (q*x)) (Icc u v)).inv₀
      (fun x hx=>mul_ne_zero
        (abs_pos.mp ((mul_pos hP (sub_pos.mpr (hu.trans_le hx.1))).trans_le (hs x hx).1))
        (abs_pos.mp (hQ.trans_le (hs x hx).2)))
  have hRc : ContinuousOn R (Icc u v) := hK.mul (by fun_prop)
  have hSc : ContinuousOn S (Icc u v) := hK.mul (by fun_prop)
  rw [← uIcc_of_le huv] at hRc hSc
  have he (x : ℝ) : ψ x*scalarLead n ((a:ℝ)*x)*scalarLead n ((b:ℝ)*x) =
      W^2/8*(R x-S x) := by
    unfold scalarLead abelU R S K leadDen p q N W
    rw [show (2*(n:ℝ)+1)*Real.pi*((a:ℝ)*x)=((2*(n:ℝ)+1)*Real.pi*(a:ℝ))*x by ring,
        show (2*(n:ℝ)+1)*Real.pi*((b:ℝ)*x)=((2*(n:ℝ)+1)*Real.pi*(b:ℝ))*x by ring,
        show (2*(n:ℝ)+1)*Real.pi*((a:ℝ)-b)*x=
           ((2*(n:ℝ)+1)*Real.pi*(a:ℝ))*x-((2*(n:ℝ)+1)*Real.pi*(b:ℝ))*x by ring,
        show (2*(n:ℝ)+1)*Real.pi*((a:ℝ)+b)*x=
           ((2*(n:ℝ)+1)*Real.pi*(a:ℝ))*x+((2*(n:ℝ)+1)*Real.pi*(b:ℝ))*x by ring,
        Real.cos_sub,Real.cos_add,
        show Real.pi*((a:ℝ)*x)=Real.pi*(a:ℝ)*x by ring,
        show Real.pi*((b:ℝ)*x)=Real.pi*(b:ℝ)*x by ring]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (hRc.intervalIntegrable) (hSc.intervalIntegrable)]
  rw [← mul_assoc,abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)*(W^2/8))]
  have h := (abs_sub (∫ x in u..v,R x) (∫ x in u..v,S x)).trans (add_le_add hR hS)
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  change (n:ℝ)*(W^2/8)*(2*A/(|N*((a:ℝ)-b)| *(u-r))+2*A/(|N*((a:ℝ)+b)| *(u-r)))=_
  unfold W N A p q
  ring

#print axioms oscillatory_noncommon_lead_den
#print axioms noncommon_lead_product_bound
end SineSharpLower
