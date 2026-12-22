/- SPDX-License-Identifier: MIT -/
import GeneralLpGeometry
import GeneralLpPartition
import GeneralLpPrefixIntegrable

set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global

def prefixCycleShift (M : ℕ) : ℝ := 1/(2*((M:ℝ)+1))

theorem prefixCycleShift_pos (M : ℕ) : 0 < prefixCycleShift M := by
  unfold prefixCycleShift
  positivity

theorem prefixCycleShift_lt_one (M : ℕ) : prefixCycleShift M < 1 := by
  unfold prefixCycleShift
  apply (div_lt_iff₀ (by positivity)).2
  nlinarith [Nat.cast_nonneg (α:=ℝ) M]

theorem prefixCycleShift_dilate_lt_one (M m : ℕ) (hm : m<M) :
    ((m:ℝ)+1)*prefixCycleShift M < 1 := by
  unfold prefixCycleShift
  have h : (m:ℝ)+1 ≤ (M:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hm.le
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ (by positivity)).2
  nlinarith [Nat.cast_nonneg (α:=ℝ) M]

theorem prefixCycleShift_left_nonresonant (M : ℕ) :
    ∀ m<M, ¬modeResonant m (prefixCycleShift M) := by
  intro m hm hr
  obtain ⟨k,hk⟩ := hr
  have h0 : (0:ℝ) < (k:ℝ) := by rw [hk]; exact mul_pos (by positivity) (prefixCycleShift_pos M)
  have h1 : (k:ℝ)<1 := by rw [hk]; exact prefixCycleShift_dilate_lt_one M m hm
  have h0' : 0<k := by exact_mod_cast h0
  have h1' : k<1 := by exact_mod_cast h1
  omega

theorem prefixCycleShift_right_nonresonant (M : ℕ) :
    ∀ m<M, ¬modeResonant m (prefixCycleShift M+1) := by
  intro m hm hr
  obtain ⟨k,hk⟩ := hr
  apply prefixCycleShift_left_nonresonant M m hm
  refine ⟨k-(m:ℤ)-1,?_⟩
  push_cast
  rw [hk]
  ring

/-- The shifted compact period interval lists precisely the resonances in (0,1],
including 1 instead of 0. -/
theorem mem_prefixResonantCenters_cycle (M : ℕ) (r : ℝ) :
    r∈prefixResonantCenters M (prefixCycleShift M) (prefixCycleShift M+1) ↔
      r∈Ioc 0 1 ∧ ∃ m<M, modeResonant m r := by
  rw [mem_prefixResonantCenters]
  constructor
  · rintro ⟨hr,m,hm,hrm⟩
    refine ⟨⟨(prefixCycleShift_pos M).trans_le hr.1,?_⟩,m,hm,hrm⟩
    obtain ⟨k,hk⟩ := hrm
    have hlt : (k:ℝ)<(m:ℝ)+2 := by
      rw [hk]
      calc
        _ ≤ ((m:ℝ)+1)*(prefixCycleShift M+1) :=
          mul_le_mul_of_nonneg_left hr.2 (by positivity)
        _ < _ := by linarith [prefixCycleShift_dilate_lt_one M m hm]
    have hk' : k < (m:ℤ)+2 := by exact_mod_cast hlt
    have hk'' : (k:ℝ)≤(m:ℝ)+1 := by exact_mod_cast (show k≤(m:ℤ)+1 by omega)
    rw [hk] at hk''
    apply (mul_le_mul_iff_right₀ (show 0 < (m:ℝ)+1 by positivity)).mp
    simpa only [mul_one] using hk''
  · rintro ⟨hr,m,hm,hrm⟩
    refine ⟨⟨?_,hr.2.trans (by linarith [prefixCycleShift_pos M])⟩,m,hm,hrm⟩
    obtain ⟨k,hk⟩ := hrm
    have h0 : 0 < (k:ℝ) := by rw [hk]; exact mul_pos (by positivity) hr.1
    have hk' : 0<k := by exact_mod_cast h0
    have hk'' : (1:ℝ)≤(k:ℝ) := by exact_mod_cast (show (1:ℤ)≤k by omega)
    rw [hk] at hk''
    apply le_of_lt
    apply (mul_lt_mul_iff_right₀ (show 0 < (m:ℝ)+1 by positivity)).mp
    exact (prefixCycleShift_dilate_lt_one M m hm).trans_le hk''

theorem centeredErrorPrefix_periodic (n M : ℕ) :
    Function.Periodic (centeredErrorPrefix n M) 1 := by
  intro x
  unfold centeredErrorPrefix
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  rw [show ((m:ℝ)+1)*(x+1) = ((m:ℝ)+1)*x+((m:ℤ)+1 : ℤ) by push_cast; ring,cosTailError_add_int]

/-- Actual finite Fourier prefix weak law on one entire period, with no
conditional geometry hypotheses or integrability assumptions. -/
theorem centeredErrorPrefix_cycle_tendsto (M : ℕ) (p : ℝ) (hp : 1<p)
    (ψ : ℝ → ℝ) (hψ : Continuous ψ) (hper : Function.Periodic ψ 1)
    (G : ℝ) (hG : 0≤G) (hb : ∀ x, |ψ x|≤G) :
    Tendsto (fun n : ℕ => (n:ℝ)*(∫ x in (0:ℝ)..1, ψ x*|centeredErrorPrefix n M x|^p)) atTop
      (𝓝 (∑ r∈prefixResonantCenters M (prefixCycleShift M) (prefixCycleShift M+1),
        ψ r*(∫ y, |centeredPrefixProfile M r y|^p))) := by
  let a := prefixCycleShift M
  have hab : a≤a+1 := by linarith
  obtain ⟨δ,c,κ,hδ,hc,hκ,hsep,hsub,hdisj,houter⟩ :=
    prefixResonantCenters_partition M a (a+1) (prefixCycleShift_left_nonresonant M) (prefixCycleShift_right_nonresonant M)
  have ht := centeredErrorPrefix_finite_partition_tendsto M p δ c κ a (a+1)
    hp hδ hc hκ hab _ hsep hsub hdisj houter ψ hψ G hG hb
    (fun n hn => centeredErrorPrefix_power_mul_integrableOn_Ioc n M hn p hp a (a+1) hab ψ hψ.measurable G hG hb)
  apply ht.congr
  intro n
  have hf : Function.Periodic (fun x => ψ x*|centeredErrorPrefix n M x|^p) 1 := by
    intro x
    change ψ (x+1)*|centeredErrorPrefix n M (x+1)|^p = ψ x*|centeredErrorPrefix n M x|^p
    rw [hper x,centeredErrorPrefix_periodic n M x]
  rw [hf.intervalIntegral_add_eq a 0,zero_add]

#print axioms mem_prefixResonantCenters_cycle
#print axioms centeredErrorPrefix_cycle_tendsto
end SineSquareTail
