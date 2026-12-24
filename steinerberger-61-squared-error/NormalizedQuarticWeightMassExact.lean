/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticWeightSeries
import Mathlib.Analysis.Real.Pi.Leibniz
set_option warningAsError true
noncomputable section
open Filter Finset
open scoped Topology
namespace NormalizedQuarticGap

theorem q1Weight_diff (k : ℕ) :
    qWeight 1 k=(2/Real.pi)*(1/(2*(k:ℝ)+1)-1/(2*(k:ℝ)+3)) := by
  unfold qWeight
  push_cast
  have h : 0<((k:ℝ)+1)^2-1/4 := by nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  field_simp [h.ne']
  ring_nf
  have hd : (3+(k:ℝ)*8+(k:ℝ)^2*4)≠0 := by positivity
  calc
    _ = (3+(k:ℝ)*8+(k:ℝ)^2*4)*(3+(k:ℝ)*8+(k:ℝ)^2*4)⁻¹*4 := by ring
    _ = 4 := by rw [mul_inv_cancel₀ hd,one_mul]

theorem q2Weight_diff (k : ℕ) :
    qWeight 2 k=(2/Real.pi)*(1/(4*(k:ℝ)+3)-1/(4*(k:ℝ)+5)) := by
  unfold qWeight
  push_cast
  have h : 0<(2:ℝ)^2*((k:ℝ)+1)^2-1/4 := by nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  field_simp [h.ne']
  ring_nf
  have hd : (15+(k:ℝ)*32+(k:ℝ)^2*16)≠0 := by positivity
  calc
    _ = (15+(k:ℝ)*32+(k:ℝ)^2*16)*(15+(k:ℝ)*32+(k:ℝ)^2*16)⁻¹*4 := by ring
    _ = 4 := by rw [mul_inv_cancel₀ hd,one_mul]

theorem q1Weight_prefix (n : ℕ) :
    (∑ k∈Finset.range n,qWeight 1 k)=(2/Real.pi)*(1-1/(2*(n:ℝ)+1)) := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [Finset.sum_range_succ,ih,q1Weight_diff]
    push_cast
    ring

theorem qWeightMass_one_exact : qWeightMass 1=2/Real.pi := by
  have h := (qWeight_summable 1 (by decide)).hasSum.tendsto_sum_nat
  simp_rw [q1Weight_prefix] at h
  have hden : Tendsto (fun n : ℕ=>2*(n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have htail : Tendsto (fun n : ℕ=>1/(2*(n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have h' : Tendsto (fun n : ℕ=>(2/Real.pi)*(1-1/(2*(n:ℝ)+1))) atTop (𝓝 (2/Real.pi)) := by
    simpa only [sub_zero,mul_one] using (tendsto_const_nhds (x:=2/Real.pi)).mul
      ((tendsto_const_nhds (x:=1)).sub htail)
  exact tendsto_nhds_unique h h'

def leibnizTerm (i : ℕ) : ℝ := (-1:ℝ)^i/(2*(i:ℝ)+1)

theorem leibnizTerm_odd (n : ℕ) :
    leibnizTerm (2*n+1)= -1/(4*(n:ℝ)+3) := by
  unfold leibnizTerm
  rw [pow_add,pow_mul]
  norm_num
  ring

theorem leibnizTerm_even_succ (n : ℕ) :
    leibnizTerm (2*n+2)=1/(4*(n:ℝ)+5) := by
  unfold leibnizTerm
  rw [pow_add,pow_mul]
  norm_num
  ring

theorem q2Weight_prefix (n : ℕ) :
    (∑ k∈Finset.range n,qWeight 2 k)=(2/Real.pi)*(1-∑ i∈Finset.range (2*n+1),leibnizTerm i) := by
  induction n with
  | zero=>simp [leibnizTerm]
  | succ n ih=>
    have he : (∑ i∈Finset.range (2*(n+1)+1),leibnizTerm i) =
        (∑ i∈Finset.range (2*n+1),leibnizTerm i) + leibnizTerm (2*n+1) + leibnizTerm (2*n+2) := by
      rw [show 2*(n+1)+1=(2*n+2)+1 by omega,Finset.sum_range_succ,
        show 2*n+2=(2*n+1)+1 by omega,Finset.sum_range_succ]
    rw [Finset.sum_range_succ,ih,q2Weight_diff,he,leibnizTerm_odd,leibnizTerm_even_succ]
    ring

/-- Exact even-denominator total used by the normalized p=4 paper's
sharper tail-constant estimates. -/
theorem qWeightMass_two_exact : qWeightMass 2=2/Real.pi-1/2 := by
  have h := (qWeight_summable 2 (by decide)).hasSum.tendsto_sum_nat
  simp_rw [q2Weight_prefix] at h
  have hseq : Tendsto (fun n : ℕ=>2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n=>by simp;omega) tendsto_id
  have hLeib : Tendsto (fun n : ℕ=>∑ i∈Finset.range (2*n+1),leibnizTerm i)
      atTop (𝓝 (Real.pi/4)) := by
    exact (Real.tendsto_sum_pi_div_four.comp hseq).congr (fun n=>rfl)
  have h' := (tendsto_const_nhds (x:=2/Real.pi)).mul ((tendsto_const_nhds (x:=1)).sub hLeib)
  have hEq := tendsto_nhds_unique h h'
  unfold qWeightMass
  rw [hEq]
  field_simp
  ring

#print axioms qWeightMass_one_exact
#print axioms qWeightMass_two_exact
end NormalizedQuarticGap
