/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
set_option warningAsError true
noncomputable section
open Filter Topology
open scoped Topology
namespace SineGeneralP

def weightedPrefix (w : ℕ→ℝ) (N : ℕ) : ℝ := ∑ q∈Finset.range (N+1),w q
def weightedPowerTerm (w : ℕ→ℝ) (s : ℝ) (q : ℕ) : ℝ := w q*(q:ℝ)^(-s)

theorem weightedPowerTerm_nonneg {w : ℕ→ℝ} (hw : ∀ q,0≤w q) (s : ℝ) (q : ℕ) :
    0≤weightedPowerTerm w s q := mul_nonneg (hw q) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem weightedPowerTerm_summable_of_gt_two {w : ℕ→ℝ} (hw : ∀ q,0≤w q)
    (hw' : ∀ q,w q≤q) {s : ℝ} (hs : 2<s) :
    Summable (weightedPowerTerm w s) := by
  have h := (Real.summable_nat_rpow (p:=1-s)).mpr (by linarith)
  apply h.of_nonneg_of_le (weightedPowerTerm_nonneg hw s)
  intro q
  by_cases hq : q=0
  · subst q
    have he : w 0=0 := le_antisymm (by simpa using hw' 0) (hw 0)
    simp [weightedPowerTerm,he]
    positivity
  have hq0 : 0<(q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq
  unfold weightedPowerTerm
  calc
    _ ≤ (q:ℝ)*(q:ℝ)^(-s) := mul_le_mul_of_nonneg_right (hw' q) (Real.rpow_nonneg hq0.le _)
    _ = (q:ℝ)^(1:ℝ)*(q:ℝ)^(-s) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hq0]; ring

theorem weightedPowerTerm_two_not_summable {w : ℕ→ℝ} {c : ℝ} (hw : ∀ q,0≤w q)
    (hc : 0<c) (hphi : Tendsto (fun N : ℕ => weightedPrefix w N/(N:ℝ)^2) atTop (𝓝 c)) :
    ¬ Summable (weightedPowerTerm w 2) := by
  intro hs
  let f := weightedPowerTerm w 2
  let F (N : ℕ) := ∑ q∈Finset.range (N+1),f q
  have hshift : Tendsto (fun N : ℕ => N+1) atTop atTop := by
    exact tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun N hN => by omega
  have hF : Tendsto F atTop (𝓝 (∑' q,f q)) :=
    hs.hasSum.tendsto_sum_nat.comp hshift
  have htwice : Tendsto (fun N : ℕ => 2*N) atTop atTop := by
    exact tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun N hN => by omega
  have hgap : Tendsto (fun N : ℕ => F (2*N)-F N) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,sub_self] using (hF.comp htwice).sub hF
  have hbig : Tendsto (fun N : ℕ => weightedPrefix w (2*N)/(N:ℝ)^2) atTop (𝓝 (4*c)) := by
    have hh := ((hphi.comp htwice).const_mul 4)
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    have hn0 : (N:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hN
    change 4*(weightedPrefix w (2*N)/((2*N:ℕ):ℝ)^2)=_
    push_cast
    field_simp [hn0]
    ring
  have hlim : Tendsto (fun N : ℕ => (weightedPrefix w (2*N)-weightedPrefix w N)/(4*(N:ℝ)^2))
      atTop (𝓝 ((4*c-c)/4)) := by
    have hh := (hbig.sub hphi).div_const (4:ℝ)
    refine hh.congr (fun N => ?_)
    ring
  have hle : ∀ᶠ N : ℕ in atTop,
      (weightedPrefix w (2*N)-weightedPrefix w N)/(4*(N:ℝ)^2)≤F (2*N)-F N := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    have hn0 : 0<(N:ℝ) := by exact_mod_cast hN
    have he : 2*N+1=(N+1)+N := by omega
    unfold weightedPrefix F
    rw [he]
    have hW : (∑ q∈Finset.range ((N+1)+N), w q)-(∑ q∈Finset.range (N+1), w q)
        =∑ q∈Finset.range N,w (N+1+q) := by rw [Finset.sum_range_add,add_sub_cancel_left]
    have hF' : (∑ q∈Finset.range ((N+1)+N), f q)-(∑ q∈Finset.range (N+1), f q)
        =∑ q∈Finset.range N,f (N+1+q) := by rw [Finset.sum_range_add,add_sub_cancel_left]
    rw [hW,hF',div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k hk
    have hqN : k<N := Finset.mem_range.mp hk
    let q := N+1+k
    have hq0 : 0<(q:ℝ) := by exact_mod_cast (show 0<q by dsimp [q]; omega)
    have hq2 : (q:ℝ)≤2*(N:ℝ) := by exact_mod_cast (show q≤2*N by dsimp [q]; omega)
    have hqpow : (q:ℝ)^2≤4*(N:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hq2) (show 0≤2*(N:ℝ)+(q:ℝ) by positivity)]
    rw [← div_eq_mul_inv]
    change w q/(4*(N:ℝ)^2)≤weightedPowerTerm w 2 q
    unfold weightedPowerTerm
    rw [Real.rpow_neg hq0.le,Real.rpow_two,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (hw q) (sq_pos_of_pos hq0) hqpow
  have hh := le_of_tendsto_of_tendsto hlim hgap hle
  linarith

theorem weightedPowerTerm_summable_iff {w : ℕ→ℝ} {c : ℝ} (hw : ∀ q,0≤w q)
    (hw' : ∀ q,w q≤q) (hc : 0<c)
    (hphi : Tendsto (fun N : ℕ => weightedPrefix w N/(N:ℝ)^2) atTop (𝓝 c))
    {s : ℝ} : Summable (weightedPowerTerm w s) ↔ 2<s := by
  refine ⟨?_,weightedPowerTerm_summable_of_gt_two hw hw'⟩
  intro hs
  by_contra! h
  apply weightedPowerTerm_two_not_summable hw hc hphi
  apply hs.of_nonneg_of_le (weightedPowerTerm_nonneg hw 2)
  intro q
  by_cases hq : q=0
  · subst q
    have he : w 0=0 := le_antisymm (by simpa using hw' 0) (hw 0)
    simp [weightedPowerTerm,he]
  have hq1 : 1≤(q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)) (hw q)

#print axioms weightedPowerTerm_summable_iff
end SineGeneralP
