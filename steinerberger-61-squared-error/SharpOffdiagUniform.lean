/- SPDX-License-Identifier: MIT -/
import SharpAllOffdiagRate
import SharpOffdiagEventualDomination
import SharpPairGlobal
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set intervalIntegral Finset
namespace SineSharpLower
open Stein61 Stein61Rate Stein61Fourier SineSquareTail SineSharpPair SineGeneralP

def rawPairTestError (n : ℕ) (ψ : ℝ→ℝ) (z : ℕ×ℕ) : ℝ :=
  (n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*actualTailPair n (z.1+1) (z.2+1) x)-
    (((z.1+1).gcd (z.2+1)):ℝ)/(2*max ((z.1:ℝ)+1) ((z.2:ℝ)+1))*
    reducedGridTest ((z.1+1).gcd (z.2+1)) ψ 0

def scaledOffdiagPair (n : ℕ) (ψ : ℝ→ℝ) (z : ℕ×ℕ) : ℝ :=
  if z.1=z.2 then 0 else coeff z.1*coeff z.2*((n:ℝ)/Real.log (n:ℝ))*rawPairTestError n ψ z

/-- Uniform cancellation over the entire weighted actual off-diagonal
series, on the n/log n scale. The envelope is independent of the test. -/
theorem actual_offdiag_uniform_vanishing (G : ℝ) (hG : 0≤G) (L : NNReal) :
    ∃ B : ℕ→ℝ, Tendsto B atTop (𝓝 0) ∧ ∀ (n : ℕ) (_hn : 2≤n)
      (ψ : ℝ→ℝ) (_hψ : LipschitzWith L ψ) (_hp : Function.Periodic ψ 1)
      (_hb : ∀ x, |ψ x|≤G),
      |∑' z,scaledOffdiagPair n ψ z|≤B n := by
  classical
  let A := 4*G/Real.log 2
  let H := (L:ℝ)*(4*(logSinRateConst+2)/Real.log 2+2)
  let C (z : ℕ×ℕ) := coeff z.1*coeff z.2*(A+H*(3+Real.log ((z.1:ℝ)+1)+Real.log ((z.2:ℝ)+1)))
  have hl2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hconst : 0≤logSinRateConst+2 := by linarith [logSinRateConst_nonneg]
  have hA : 0≤A := by dsimp [A]; positivity
  have hH : 0≤H := by dsimp [H]; positivity
  have hlogs (j : ℕ) : 0≤Real.log ((j:ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) j])
  have hM0 (z : ℕ×ℕ) : 0≤3+Real.log ((z.1:ℝ)+1)+Real.log ((z.2:ℝ)+1) := by
    linarith [hlogs z.1,hlogs z.2]
  have hC0 (z : ℕ×ℕ) : 0≤A+H*(3+Real.log ((z.1:ℝ)+1)+Real.log ((z.2:ℝ)+1)) :=
    add_nonneg hA (mul_nonneg hH (hM0 z))
  have hC (z : ℕ×ℕ) : 0≤C z := by
    dsimp [C]
    exact mul_nonneg (mul_nonneg (sharp_coeff_nonneg _) (sharp_coeff_nonneg _)) (hC0 z)
  have hSC : Summable C := by
    apply (weightedAggregate coeff A H hA hH sharp_coeff_nonneg coeff_hasSum.summable
      sharp_coeff_log_summable
      (fun z=>A+H*(3+Real.log ((z.1:ℝ)+1)+Real.log ((z.2:ℝ)+1))) ?_).1
    intro z
    rw [abs_of_nonneg (hC0 z)]
  have hE (z : ℕ×ℕ) : ∃ D : ℝ, 0≤D ∧ ∃ N : ℕ, ∀ n≥N, ∀ ψ : ℝ→ℝ,
      LipschitzWith L ψ → Function.Periodic ψ 1 → (∀ x, |ψ x|≤G) →
      |scaledOffdiagPair n ψ z|≤D/Real.log (n:ℝ) := by
    by_cases he : z.1=z.2
    · exact ⟨0,le_rfl,0,fun n _ ψ _ _ _=>by simp [scaledOffdiagPair,he]⟩
    · have hne : z.1+1≠z.2+1 := by omega
      obtain ⟨K,hK,N,hR⟩ := actual_distinct_pair_test_eventual_rate (z.1+1) (z.2+1) (Nat.succ_pos _) (Nat.succ_pos _) hne G hG L
      refine ⟨coeff z.1*coeff z.2*K,mul_nonneg (mul_nonneg (sharp_coeff_nonneg _) (sharp_coeff_nonneg _)) hK,
        max N 2,?_⟩
      intro n hn ψ hψ hp hb
      have hn2 : 2≤n := (le_max_right _ _).trans hn
      have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
      have hln : 0<Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
      have h := hR n ((le_max_left _ _).trans hn) ψ hψ hp hb
      have h' : |rawPairTestError n ψ z|≤K/(n:ℝ) := by simpa [rawPairTestError,Nat.cast_succ] using h
      rw [scaledOffdiagPair,if_neg he,abs_mul,abs_of_nonneg (show 0≤coeff z.1*coeff z.2*((n:ℝ)/Real.log (n:ℝ)) by
        exact mul_nonneg (mul_nonneg (sharp_coeff_nonneg _) (sharp_coeff_nonneg _)) (by positivity))]
      refine (mul_le_mul_of_nonneg_left h' (show 0≤coeff z.1*coeff z.2*((n:ℝ)/Real.log (n:ℝ)) by
        exact mul_nonneg (mul_nonneg (sharp_coeff_nonneg _) (sharp_coeff_nonneg _)) (by positivity))).trans_eq ?_
      field_simp
  choose D hD N hDbd using hE
  refine ⟨fun n=>∑' z,eventualLogEnvelope C D N n z,eventualLogEnvelope_tendsto_zero C D N hC hD hSC,?_⟩
  intro n hn ψ hψ hp hb
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hnR : (2:ℝ)≤n := by exact_mod_cast hn
  have hl : Real.log 2≤Real.log (n:ℝ) := Real.log_le_log (by norm_num) hnR
  have hln := hl2.trans_le hl
  have hLip (x y : ℝ) : |ψ x-ψ y|≤(L:ℝ)*|x-y| := by simpa only [Real.dist_eq] using hψ.dist_le_mul x y
  have he (z : ℕ×ℕ) : |scaledOffdiagPair n ψ z|≤C z := by
    by_cases hd : z.1=z.2
    · simpa [scaledOffdiagPair,hd] using hC z
    · let M := 3+Real.log ((z.1:ℝ)+1)+Real.log ((z.2:ℝ)+1)
      have hM : 0≤M := hM0 z
      have h := actual_all_pair_test n (z.1+1) (z.2+1) hn (Nat.succ_pos _) (Nat.succ_pos _)
        ψ hψ.continuous.measurable hp G (L:ℝ) hG (by positivity) hb hLip
      have hraw : |rawPairTestError n ψ z|≤4*G/(n:ℝ)+(L:ℝ)*pairTailL1 n*M := by
        simpa [rawPairTestError,M,Nat.cast_succ] using h
      have hL1 := pairTailL1_bound n hn
      have hscale : (n:ℝ)/Real.log (n:ℝ)*pairTailL1 n≤4*(logSinRateConst+2)/Real.log 2+2 := by
        calc
          _ ≤ ((n:ℝ)/Real.log (n:ℝ))*(2*((logSinRateConst+2)*(2/(n:ℝ))+Real.log n/(n:ℝ))) :=
            mul_le_mul_of_nonneg_left hL1 (by positivity)
          _ = 4*(logSinRateConst+2)/Real.log (n:ℝ)+2 := by field_simp; ring
          _ ≤ _ := add_le_add_left (div_le_div_of_nonneg_left (show 0≤4*(logSinRateConst+2) by positivity) hl2 hl) _
      have hsA : (n:ℝ)/Real.log (n:ℝ)*(4*G/(n:ℝ))≤A := by
        calc
          _ = 4*G/Real.log (n:ℝ) := by field_simp
          _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hl2 hl
      have hm := mul_le_mul_of_nonneg_right hscale (show 0≤(L:ℝ)*M by positivity)
      have hw : 0≤coeff z.1*coeff z.2 := mul_nonneg (sharp_coeff_nonneg _) (sharp_coeff_nonneg _)
      rw [scaledOffdiagPair,if_neg hd,abs_mul,abs_of_nonneg (mul_nonneg hw (by positivity))]
      calc
        _ ≤ coeff z.1*coeff z.2*((n:ℝ)/Real.log (n:ℝ))*(4*G/(n:ℝ)+(L:ℝ)*pairTailL1 n*M) :=
          mul_le_mul_of_nonneg_left hraw (mul_nonneg hw (by positivity))
        _ = coeff z.1*coeff z.2*((n:ℝ)/Real.log (n:ℝ)*(4*G/(n:ℝ))+
          ((n:ℝ)/Real.log (n:ℝ)*pairTailL1 n)*((L:ℝ)*M)) := by ring
        _ ≤ coeff z.1*coeff z.2*(A+(4*(logSinRateConst+2)/Real.log 2+2)*((L:ℝ)*M)) :=
          mul_le_mul_of_nonneg_left (add_le_add hsA hm) hw
        _ = C z := by unfold C H M; ring
  exact test_family_tsum_le_eventualLogEnvelope C D N hC hD hSC scaledOffdiagPair n hn ψ
    (fun z=>⟨he z,fun hz=> hDbd z n hz ψ hψ hp hb⟩)
#print axioms actual_offdiag_uniform_vanishing
end SineSharpLower
