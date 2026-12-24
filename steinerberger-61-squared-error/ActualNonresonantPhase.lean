/- SPDX-License-Identifier: MIT -/
import SharpScalarAbelBridge
import GeneralLpLocalProfile
set_option warningAsError true
noncomputable section
open Filter Set
open scoped Topology
namespace SineResonance
open Stein61 Stein61Rate SineSquareTail SineSharpLower

/-- Extend the exact actual scalar Abel estimate to the entire open unit
interval by reflection. The sign convention is cosTailError = −T_n. -/
theorem scalar_abel_actual_unit (n : ℕ) (x : ℝ) (hx : 0<x) (hx1 : x<1) :
    |2*Real.sin (Real.pi*x)*cosTailError n x-abelW n*abelU n x|
      ≤ abelW n*abelW (n+1)/Real.sin (Real.pi*x) := by
  by_cases hh : x≤1/2
  · exact scalar_abel_actual n x hx hh
  · have h := scalar_abel_actual n (1-x) (by linarith) (by linarith)
    have hS : Real.sin (Real.pi*(1-x))=Real.sin (Real.pi*x) := by
      rw [show Real.pi*(1-x)=Real.pi-Real.pi*x by ring,Real.sin_pi_sub]
    have hT : cosTailError n (1-x)=cosTailError n x := by
      rw [show 1-x=(-x)+((1:ℤ):ℝ) by norm_num; ring,cosTailError_add_int,cosTailError_neg]
    have hU : abelU n (1-x)=abelU n x := by
      unfold abelU
      rw [show (2*(n:ℝ)+1)*Real.pi*(1-x)=
        (2*(n:ℝ))*Real.pi+(Real.pi-(2*(n:ℝ)+1)*Real.pi*x) by ring,
        add_comm,show (2*(n:ℝ))*Real.pi=(n:ℝ)*(2*Real.pi) by ring,
        Real.sin_add_nat_mul_two_pi,Real.sin_pi_sub]
    rwa [hS,hT,hU] at h

theorem nat_mul_abelW_tendsto :
    Tendsto (fun n : ℕ => (n:ℝ)*abelW n) atTop (𝓝 1) := by
  have he (n : ℕ) : (n:ℝ)*abelW n=1-abelW n := by
    unfold abelW
    field_simp
    ring
  simp_rw [he]
  simpa only [sub_zero] using (abelW_tendsto.const_sub 1)

/-- General actual nonresonant first-order Abel transfer along any
integer subsequence. A supplied phase limit determines the exact scalar
coefficient, not just an order envelope. -/
theorem actual_nonresonant_first_order_via_phase (n : ℕ→ℕ) (hn : Tendsto n atTop atTop)
    (x : ℕ→ℝ) (r u : ℝ) (hr : 0<r) (hr1 : r<1)
    (hx : Tendsto x atTop (𝓝 r))
    (hu : Tendsto (fun k=>abelU (n k) (x k)) atTop (𝓝 u)) :
    Tendsto (fun k=>(n k:ℝ)*cosTailError (n k) (x k)) atTop
      (𝓝 (u/(2*Real.sin (Real.pi*r)))) := by
  have hs : 0<Real.sin (Real.pi*r) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hx0 : ∀ᶠ k in atTop, 0<x k := (tendsto_order.1 hx).1 0 hr
  have hx1 : ∀ᶠ k in atTop, x k<1 := (tendsto_order.1 hx).2 1 hr1
  have hsin : Tendsto (fun k=>Real.sin (Real.pi*x k)) atTop
      (𝓝 (Real.sin (Real.pi*r))) :=
    (Real.continuous_sin.continuousAt.tendsto.comp (hx.const_mul Real.pi))
  have hW := nat_mul_abelW_tendsto.comp hn
  have hW' : Tendsto (fun k=>abelW (n k+1)) atTop (𝓝 0) := by
    apply abelW_tendsto.comp
    refine tendsto_atTop.2 fun j=>?_
    filter_upwards [tendsto_atTop.1 hn j] with k hk
    omega
  have hrem : Tendsto (fun k=>(n k:ℝ)*abelW (n k)*abelW (n k+1)/
      Real.sin (Real.pi*x k)) atTop (𝓝 0) := by
    change Tendsto ((fun k=>(n k:ℝ)*abelW (n k)*abelW (n k+1)) /
      (fun k=>Real.sin (Real.pi*x k))) atTop (𝓝 0)
    simpa only [Function.comp_apply,one_mul,mul_zero,zero_div] using
      ((hW.mul hW').div hsin hs.ne')
  let e (k : ℕ) := (n k:ℝ)*(2*Real.sin (Real.pi*x k)*cosTailError (n k) (x k)-
    abelW (n k)*abelU (n k) (x k))
  have hbound : ∀ᶠ k in atTop, ‖e k‖≤(n k:ℝ)*abelW (n k)*abelW (n k+1)/
      Real.sin (Real.pi*x k) := by
    filter_upwards [hx0,hx1] with k hk0 hk1
    have hh := scalar_abel_actual_unit (n k) (x k) hk0 hk1
    unfold e
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans_eq (by ring)
  have he : Tendsto e atTop (𝓝 0) := squeeze_zero_norm' hbound hrem
  have hmain : Tendsto (fun k=>(n k:ℝ)*abelW (n k)*abelU (n k) (x k)) atTop (𝓝 u) := by
    simpa only [Function.comp_apply,one_mul] using hW.mul hu
  have hj := he.add hmain
  have hj' : Tendsto (fun k=>2*Real.sin (Real.pi*x k)*((n k:ℝ)*cosTailError (n k) (x k)))
      atTop (𝓝 u) := by
    have heq : (fun k=>e k+(n k:ℝ)*abelW (n k)*abelU (n k) (x k))=
        (fun k=>2*Real.sin (Real.pi*x k)*((n k:ℝ)*cosTailError (n k) (x k))) := by
      funext k
      unfold e
      ring
    simpa only [zero_add,heq] using hj
  have hdiv := hj'.div (hsin.const_mul 2) (mul_pos (by norm_num) hs).ne'
  apply hdiv.congr'
  filter_upwards [hx0,hx1] with k hk0 hk1
  have hs' : 0<Real.sin (Real.pi*x k) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  change 2*Real.sin (Real.pi*x k)*((n k:ℝ)*cosTailError (n k) (x k))/
      (2*Real.sin (Real.pi*x k))=_
  field_simp [hs'.ne']

/-- Residue-progression phase identity at a rational nonresonant point. -/
theorem abelU_rational_progression (Q h j k : ℕ) (hQ : 0<Q)
    (hn : 0<Q*k+j) (y : ℝ) :
    abelU (Q*k+j) ((h:ℝ)/(Q:ℝ)+y/(Q*k+j:ℕ))=
      Real.sin ((2*(j:ℝ)+1)*Real.pi*((h:ℝ)/(Q:ℝ))+2*Real.pi*y+
        Real.pi*y/(Q*k+j:ℕ)) := by
  have hQ' : (Q:ℝ)≠0 := by exact_mod_cast hQ.ne'
  have hn' : ((Q*k+j:ℕ):ℝ)≠0 := by exact_mod_cast hn.ne'
  unfold abelU
  rw [show (2*((Q*k+j:ℕ):ℝ)+1)*Real.pi*((h:ℝ)/(Q:ℝ)+y/(Q*k+j:ℕ))=
      ((2*(j:ℝ)+1)*Real.pi*((h:ℝ)/(Q:ℝ))+2*Real.pi*y+
        Real.pi*y/(Q*k+j:ℕ))+((h*k:ℕ):ℝ)*(2*Real.pi) by
      push_cast at *
      field_simp [hQ',hn']
      ring,Real.sin_add_nat_mul_two_pi]

/-- Actual nonresonant scalar first-order limit on a residue progression,
including arbitrary microscopic displacement y. This is the finite-mode
nonresonant mass correction input, with public actual cosine-tail sign. -/
theorem actual_nonresonant_rational_progression (Q h j : ℕ) (hQ : 0<Q)
    (hh : 0<h) (hhQ : h<Q) (y : ℝ) :
    Tendsto (fun k=>((Q*k+j:ℕ):ℝ)*cosTailError (Q*k+j)
      ((h:ℝ)/(Q:ℝ)+y/(Q*k+j:ℕ))) atTop
      (𝓝 (Real.sin ((2*(j:ℝ)+1)*Real.pi*((h:ℝ)/(Q:ℝ))+2*Real.pi*y)/
        (2*Real.sin (Real.pi*((h:ℝ)/(Q:ℝ)))))) := by
  let n (k : ℕ) := Q*k+j
  let r := (h:ℝ)/(Q:ℝ)
  let x (k : ℕ) := r+y/(n k:ℝ)
  have hn : Tendsto n atTop atTop := by
    refine tendsto_atTop.2 fun a=>?_
    filter_upwards [eventually_ge_atTop a] with k hk
    change a≤Q*k+j
    have h := Nat.mul_le_mul_right k (show 1≤Q by omega)
    omega
  have hnR : Tendsto (fun k=>(n k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hi : Tendsto (fun k=>y/(n k:ℝ)) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop hnR
  have hx : Tendsto x atTop (𝓝 r) := by
    simpa only [x,add_zero] using hi.const_add r
  let u := Real.sin ((2*(j:ℝ)+1)*Real.pi*r+2*Real.pi*y)
  have hi' : Tendsto (fun k=>Real.pi*y/(n k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hnR
  have ht : Tendsto (fun k=>Real.sin ((2*(j:ℝ)+1)*Real.pi*r+2*Real.pi*y+
      Real.pi*y/(n k:ℝ))) atTop (𝓝 u) := by
    change Tendsto (Real.sin ∘ (fun k=>(2*(j:ℝ)+1)*Real.pi*r+2*Real.pi*y+
      Real.pi*y/(n k:ℝ))) atTop (𝓝 u)
    simpa only [u,add_zero] using
      Real.continuous_sin.continuousAt.tendsto.comp
        (hi'.const_add ((2*(j:ℝ)+1)*Real.pi*r+2*Real.pi*y))
  have hu : Tendsto (fun k=>abelU (n k) (x k)) atTop (𝓝 u) := by
    apply ht.congr'
    filter_upwards [tendsto_atTop.1 hn 1] with k hk
    change 1≤Q*k+j at hk
    exact (abelU_rational_progression Q h j k hQ (by omega) y).symm
  have hr : 0<r := div_pos (by exact_mod_cast hh) (by exact_mod_cast hQ)
  have hr1 : r<1 := (div_lt_one (by exact_mod_cast hQ : 0<(Q:ℝ))).2 (by exact_mod_cast hhQ)
  exact actual_nonresonant_first_order_via_phase n hn x r u hr hr1 hx hu

#print axioms scalar_abel_actual_unit
#print axioms actual_nonresonant_first_order_via_phase
#print axioms abelU_rational_progression
#print axioms actual_nonresonant_rational_progression
end SineResonance
