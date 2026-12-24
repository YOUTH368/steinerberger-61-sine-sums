/- SPDX-License-Identifier: MIT -/
import SharpPairGlobal
import CriticalCutoffAssembly
set_option warningAsError true
noncomputable section
open Filter MeasureTheory
open scoped Topology Interval
namespace CriticalOriginalConstant
open SineSquareTail Stein61 Stein61Rate Stein61Fourier Stein61Global

def criticalPairError (n : ℕ) (ψ : ℝ→ℝ) (z : ℕ×ℕ) : ℝ :=
  (n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*actualTailPair n (z.1+1) (z.2+1) x) -
      (((z.1+1).gcd (z.2+1)):ℝ)/(2*max ((z.1:ℝ)+1) ((z.2:ℝ)+1))*
        SineSharpPair.reducedGridTest ((z.1+1).gcd (z.2+1)) ψ 0

def critA : ℝ := 4/Real.log 2
def critB : ℝ := 2+4*|logSinRateConst+2|/Real.log 2

def critWeight (z : ℕ×ℕ) : ℝ :=
  coeff z.1*coeff z.2*(critA+critB*(3+Real.log ((z.1:ℝ)+1)+Real.log ((z.2:ℝ)+1)))

def critScaledPair (n : ℕ) (ψ : ℝ→ℝ) (z : ℕ×ℕ) : ℝ :=
  coeff z.1*coeff z.2*((n:ℝ)/Real.log n*criticalPairError n ψ z)

theorem critA_nonneg : 0≤critA := by unfold critA; positivity
theorem critB_nonneg : 0≤critB := by unfold critB; positivity

theorem critWeight_nonneg (z : ℕ×ℕ) : 0≤critWeight z := by
  have h1 := sharp_coeff_nonneg z.1
  have h2 := sharp_coeff_nonneg z.2
  have h3 := Real.log_nonneg (show 1≤(z.1:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) z.1])
  have h4 := Real.log_nonneg (show 1≤(z.2:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) z.2])
  unfold critWeight
  have hA := critA_nonneg
  have hB := critB_nonneg
  positivity

theorem critWeight_summable : Summable critWeight := by
  let w := fun j => coeff j*Real.log ((j:ℝ)+1)
  have hc := coeff_hasSum.summable
  have hw := sharp_coeff_log_summable
  have hw0 (j : ℕ) : 0≤w j :=
    mul_nonneg (sharp_coeff_nonneg j) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) j]))
  have h1 := hc.mul_of_nonneg hc sharp_coeff_nonneg sharp_coeff_nonneg
  have h2 := hw.mul_of_nonneg hc hw0 sharp_coeff_nonneg
  have h3 := hc.mul_of_nonneg hw sharp_coeff_nonneg hw0
  have h := (((h1.mul_left (critA+3*critB)).add (h2.mul_left critB)).add (h3.mul_left critB))
  apply h.congr
  intro z
  unfold critWeight
  ring

theorem crit_scaled_L1_bound (n : ℕ) (hn : 2≤n) :
    ((n:ℝ)/Real.log n)*pairTailL1 n≤critB := by
  have hnR : (2:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := by linarith
  have hl2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2≤Real.log n := Real.log_le_log (by norm_num) hnR
  have hlog0 : 0<Real.log n := hl2.trans_le hlog
  calc
    _ ≤ ((n:ℝ)/Real.log n)*(2*((logSinRateConst+2)*(2/(n:ℝ))+Real.log n/(n:ℝ))) :=
      mul_le_mul_of_nonneg_left (pairTailL1_bound n hn) (by positivity)
    _ = 2+4*(logSinRateConst+2)/Real.log n := by field_simp [hn0.ne',hlog0.ne'] ; ring
    _ ≤ 2+4*|logSinRateConst+2|/Real.log n := by
      gcongr
      exact le_abs_self _
    _ ≤ critB := by
      unfold critB
      gcongr

theorem critScaledPair_bound (n : ℕ) (hn : 2≤n) (ψ : ℝ→ℝ) (hψ : Measurable ψ)
    (hp : Function.Periodic ψ 1) (hb : ∀ x,|ψ x|≤1)
    (hL : ∀ x y,|ψ x-ψ y|≤|x-y|) (z : ℕ×ℕ) :
    |critScaledPair n ψ z|≤critWeight z := by
  have hnR : (2:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := by linarith
  have hlog : Real.log 2≤Real.log n := Real.log_le_log (by norm_num) hnR
  have hlog0 : 0<Real.log n := (Real.log_pos (by norm_num : (1:ℝ)<2)).trans_le hlog
  have h1 : 0≤Real.log ((z.1:ℝ)+1)  := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) z.1, Nat.cast_nonneg (α:=ℝ) z.2])
  have h2 : 0≤Real.log ((z.2:ℝ)+1)  := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) z.1, Nat.cast_nonneg (α:=ℝ) z.2])
  have hE : |criticalPairError n ψ z| ≤ 4/(n:ℝ)+pairTailL1 n*(3+Real.log ((z.1:ℝ)+1)+Real.log ((z.2:ℝ)+1)) := by
    simpa only [criticalPairError,Nat.cast_succ,mul_one,one_mul] using
      actual_all_pair_test n (z.1+1) (z.2+1) hn (Nat.succ_pos _) (Nat.succ_pos _) ψ hψ hp 1 1 (by norm_num) (by norm_num) hb
        (fun x y=>by simpa using hL x y)
  unfold critScaledPair critWeight
  rw [abs_mul,abs_of_nonneg (mul_nonneg (sharp_coeff_nonneg _) (sharp_coeff_nonneg _)),
    abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)/Real.log n)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sharp_coeff_nonneg _) (sharp_coeff_nonneg _))
  calc
    _ ≤ ((n:ℝ)/Real.log n)*(4/(n:ℝ)+pairTailL1 n*(3+Real.log ((z.1:ℝ)+1)+Real.log ((z.2:ℝ)+1))) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ = 4/Real.log n+(((n:ℝ)/Real.log n)*pairTailL1 n)*(3+Real.log ((z.1:ℝ)+1)+Real.log ((z.2:ℝ)+1)) := by
      field_simp [hn0.ne',hlog0.ne']
    _ ≤ _ := add_le_add (by unfold critA; gcongr)
      (mul_le_mul_of_nonneg_right (crit_scaled_L1_bound n hn) (by positivity))

/-- Actual pair-series uniform critical cutoff. Its summable majorant is
independent of n and both BL admissible test families. -/
theorem actual_critical_pair_cutoff (n M : ℕ) (hn : 2≤n) (ψ : ℝ→ℝ) (hψ : Measurable ψ)
    (hp : Function.Periodic ψ 1) (hb : ∀ x,|ψ x|≤1)
    (hL : ∀ x y,|ψ x-ψ y|≤|x-y|) :
    |∑' z,pairTail (critScaledPair n ψ) M z|≤∑' z,pairTail critWeight M z :=
  pair_tail_bound critWeight (critScaledPair n ψ) critWeight_summable critWeight_nonneg
    (critScaledPair_bound n hn ψ hψ hp hb hL) M

theorem actual_critical_pair_cutoff_tendsto :
    Tendsto (fun M : ℕ => ∑' z,pairTail critWeight M z) atTop (𝓝 0) :=
  pairTail_tendsto_zero critWeight critWeight_summable critWeight_nonneg

#print axioms critWeight_summable
#print axioms critScaledPair_bound
#print axioms actual_critical_pair_cutoff
#print axioms actual_critical_pair_cutoff_tendsto
end CriticalOriginalConstant
