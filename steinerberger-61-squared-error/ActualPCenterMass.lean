/- SPDX-License-Identifier: MIT -/
import GeneralPKernelProfile
import GeneralLpEnvelope
set_option warningAsError true
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal Topology
namespace SineSquareTail
open SineGeneralP Stein61Fourier

def centerProfileWeight (r : ℝ) (m : ℕ) : ℝ := by
  classical
  exact if ((m:ℝ)+1)*r ∈ Set.range (Int.cast : ℤ→ℝ) then (4/Real.pi)*sineWeight m else 0

theorem centerProfileWeight_nonneg (r : ℝ) (m : ℕ) : 0≤centerProfileWeight r m := by
  classical
  unfold centerProfileWeight
  split_ifs
  · exact mul_nonneg (by positivity) (sineWeight_nonneg m)
  · norm_num

theorem centerProfileWeight_summable (r : ℝ) : Summable (centerProfileWeight r) := by
  apply (summable_sineWeight.mul_left (4/Real.pi)).of_nonneg_of_le (centerProfileWeight_nonneg r)
  intro m
  classical
  unfold centerProfileWeight
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by positivity) (sineWeight_nonneg m)

def fullCenterProfile (r y : ℝ) : ℝ :=
  -(∑' m : ℕ, centerProfileWeight r m*cosTailErrorProfile (((m:ℝ)+1)*y))

theorem prefix_profile_eq_weighted (M : ℕ) (r y : ℝ) :
    centeredPrefixProfile M r y =
      -(∑ m ∈ Finset.range M, centerProfileWeight r m*cosTailErrorProfile (((m:ℝ)+1)*y)) := by
  classical
  unfold centeredPrefixProfile
  rw [neg_mul,neg_inj,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  unfold centerProfileWeight localModeProfile
  split_ifs <;> ring

/-- At every fixed center the finite microscopic profile moments converge to
the moment of its complete weighted mode series. -/
theorem centeredPrefixProfile_mass_tendsto (p : ℝ) (hp : 1<p) (r : ℝ) :
    Tendsto (fun M : ℕ => powerMass p (centeredPrefixProfile M r)) atTop
      (𝓝 (powerMass p (fullCenterProfile r))) := by
  have hp0 : 0<p := by linarith
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le⟩
  let K := cosTailErrorProfile
  let hK := cosTailErrorProfile_memLp p hp
  let w := centerProfileWeight r
  let f (k : ℕ) : ProfileLp p := w k • kernelFamily K hK k
  have hw := centerProfileWeight_summable r
  have hw0 := centerProfileWeight_nonneg r
  have hknorm (k : ℕ) : ‖kernelFamily K hK k‖ ≤ ‖hK.toLp K‖ :=
    dilatedLp_norm_le hp0 K hK (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  have hn : Summable (fun k => ‖f k‖) := by
    apply (hw.mul_right ‖hK.toLp K‖).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro k
    change ‖w k • kernelFamily K hK k‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw0 k)]
    exact mul_le_mul_of_nonneg_left (hknorm k) (hw0 k)
  have hs : Summable f := hn.of_norm
  let F : ProfileLp p := ∑' k,f k
  let Fm (M : ℕ) : ProfileLp p := ∑ k ∈ Finset.range M,f k
  have hlim : Tendsto Fm atTop (𝓝 F) := hs.hasSum.tendsto_sum_nat
  have ht (M : ℕ) : powerMass p (centeredPrefixProfile M r) = ‖Fm M‖^p := by
    rw [lp_norm_powerMass hp0]
    unfold powerMass
    apply integral_congr_ae
    have hm := Lp.coeFn_finsetSum (Finset.range M) f
    have hterm : ∀ᵐ x : ℝ ∂volume,∀ k : ℕ, f k x=w k*K (((k:ℝ)+1)*x) := by
      apply ae_all_iff.2
      intro k
      filter_upwards [Lp.coeFn_smul (w k) (kernelFamily K hK k),
        dilatedLp_ae K hK ((k:ℝ)+1) (by positivity)] with x h1 h2
      change (w k • kernelFamily K hK k : ProfileLp p) x = _
      rw [h1]
      change w k*(kernelFamily K hK k : ℝ→ℝ) x = _
      unfold kernelFamily
      rw [h2]
    filter_upwards [hm,hterm] with x hx hx'
    rw [prefix_profile_eq_weighted,abs_neg]
    have he : Fm M x = ∑ k ∈ Finset.range M,w k*K (((k:ℝ)+1)*x) := by
      change (∑ k ∈ Finset.range M,f k : ProfileLp p) x = _
      rw [hx]
      simp only [Finset.sum_apply,hx']
    rw [he]
  have hF : powerMass p (fullCenterProfile r) = ‖F‖^p := by
    rw [lp_norm_powerMass hp0]
    unfold powerMass fullCenterProfile
    apply integral_congr_ae
    filter_upwards [weightedKernel_ae hp0 K hK w hw hw0] with x hx
    rw [abs_neg]
    change F x = ∑' k:ℕ,w k*K (((k:ℝ)+1)*x) at hx
    rw [hx]
  rw [hF]
  simp_rw [ht]
  exact ((Real.continuousAt_rpow_const ‖F‖ p (Or.inr hp0.le)).tendsto.comp hlim.norm)

#print axioms prefix_profile_eq_weighted
#print axioms centeredPrefixProfile_mass_tendsto
end SineSquareTail
