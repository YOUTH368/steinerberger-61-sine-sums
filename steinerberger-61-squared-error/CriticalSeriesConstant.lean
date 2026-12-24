/- SPDX-License-Identifier: MIT -/
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic
set_option warningAsError true
noncomputable section
open Filter Finset
open scoped Topology BigOperators
namespace CriticalOriginalConstant

def term (k : ℕ) : ℝ := 1 / (((k:ℝ)+1)*(4*((k:ℝ)+1)^2-1)^2)

theorem partial_fraction (x : ℝ) (hx : 1≤x) :
    1/(x*(4*x^2-1)^2) =
      1/x - 1/(2*x-1) - 1/(2*x+1) +
      (1/2 : ℝ)*(1/(2*x-1)^2 - 1/(2*x+1)^2) := by
  have hx0 : x ≠ 0 := by linarith
  have hm : 2*x-1 ≠ 0 := by linarith
  have hp : 2*x+1 ≠ 0 := by linarith
  have h4 : 4*x^2-1 ≠ 0 := by nlinarith
  have h4p : 0<4*x^2-1 := by nlinarith
  have h2p : 0<2*x-1 := by linarith
  have hP : 0<1-x^2*8+x^4*16 := by
    rw [show 1-x^2*8+x^4*16=(4*x^2-1)^2 by ring]
    positivity
  have hQ : 0<1-x*4+x^2*4 := by
    rw [show 1-x*4+x^2*4=(2*x-1)^2 by ring]
    positivity
  ring_nf
  field_simp (disch := first | positivity | linarith | exact hP.ne' | exact hQ.ne')
  ring

theorem partial_sum (N : ℕ) :
    (∑ k ∈ range N,term k) =
      2*(harmonic N:ℝ)-2*(harmonic (2*N):ℝ)+3/2-
        1/(2*(N:ℝ)+1)-1/(2*(2*(N:ℝ)+1)^2) := by
  induction N with
  | zero => norm_num [harmonic_zero]
  | succ N ih =>
    rw [sum_range_succ,ih]
    unfold term
    rw [partial_fraction _ (by linarith [Nat.cast_nonneg (α:=ℝ) N])]
    rw [show 2*(N+1)=2*N+1+1 by omega, harmonic_succ (2*N+1), harmonic_succ (2*N), harmonic_succ N]
    push_cast
    have hN : 0≤(N:ℝ) := Nat.cast_nonneg N
    have h1 : (N:ℝ)+1≠0 := by linarith
    have h2 : 2*(N:ℝ)+1≠0 := by linarith
    have h3 : 2*(N:ℝ)+2≠0 := by linarith
    have h4 : 2*(N:ℝ)+3≠0 := by linarith
    ring_nf
    field_simp (disch := positivity)
    ring

theorem harmonic_diff_tendsto :
    Tendsto (fun N : ℕ => (harmonic (2*N):ℝ) - (harmonic N:ℝ)) atTop (𝓝 (Real.log 2)) := by
  have hN : Tendsto (fun N : ℕ => 2*N) atTop atTop :=
    tendsto_atTop_mono (fun n=>by change n ≤ 2*n; omega) tendsto_id
  have h := (Real.tendsto_harmonic_sub_log.comp hN).sub Real.tendsto_harmonic_sub_log
  simp only [sub_self] at h
  have h' := h.add_const (Real.log 2)
  simp only [zero_add] at h'
  apply h'.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  have hpos : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  simp only [Function.comp_apply,Nat.cast_mul,Nat.cast_ofNat]
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hpos.ne']
  ring

theorem term_hasSum : HasSum term (3/2-2*Real.log 2) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (f:=term) (fun k => by unfold term; positivity) _).2
  have hN : Tendsto (fun N : ℕ => 2*(N:ℝ)+1) atTop atTop := by
    apply tendsto_atTop_mono (fun N=>by nlinarith [Nat.cast_nonneg (α:=ℝ) N])
    exact tendsto_natCast_atTop_atTop
  have hInv : Tendsto (fun N : ℕ=>1/(2*(N:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hN
  have hInv2 : Tendsto (fun N : ℕ=>1/(2*(2*(N:ℝ)+1)^2)) atTop (𝓝 0) := by
    have h := (hInv.pow 2).const_mul (1/2:ℝ)
    simp only [zero_pow (by decide : (2:ℕ)≠0),mul_zero] at h
    apply h.congr
    intro N
    field_simp (disch := positivity)
  have h := ((harmonic_diff_tendsto.const_mul (-2:ℝ)).add_const (3/2:ℝ)).sub hInv |>.sub hInv2
  simp only [sub_zero] at h
  have hV : -2*Real.log 2+3/2=3/2-2*Real.log 2 := by ring
  rw [hV] at h
  apply h.congr
  intro N
  rw [partial_sum]
  ring

theorem term_tsum : (∑' k,term k)=3/2-2*Real.log 2 := term_hasSum.tsum_eq

def criticalWeight (k : ℕ) : ℝ := (4/(Real.pi*(4*((k:ℝ)+1)^2-1)))^2/(4*Real.pi^2*((k:ℝ)+1))

theorem criticalWeight_eq (k : ℕ) : criticalWeight k = (4/Real.pi^4)*term k := by
  unfold criticalWeight term
  have hk : (k:ℝ)+1≠0 := by positivity
  have h4 : 4*((k:ℝ)+1)^2-1≠0 := by nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  have hpi : Real.pi≠0 := Real.pi_pos.ne'
  field_simp [hk,h4,hpi]

theorem criticalWeight_hasSum : HasSum criticalWeight ((6-8*Real.log 2)/Real.pi^4) := by
  have h := term_hasSum.mul_left (4/Real.pi^4)
  simp_rw [←criticalWeight_eq] at h
  have he : 4/Real.pi^4*(3/2-2*Real.log 2)=(6-8*Real.log 2)/Real.pi^4 := by ring
  rw [he] at h
  exact h

#print axioms partial_fraction
#print axioms partial_sum
#print axioms harmonic_diff_tendsto
#print axioms term_hasSum
#print axioms criticalWeight_hasSum
end CriticalOriginalConstant
