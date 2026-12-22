/- SPDX-License-Identifier: MIT -/
import ActualPCenterMass
import ActualPDenominatorPlus
set_option warningAsError true
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal Topology
namespace SineSquareTail
open SineGeneralP Stein61Fourier
theorem resonant_centerProfile_eq_denom (r : ℝ) (q : ℕ) (hq : 0<q) (hc : ∀m : ℕ, ((m:ℝ)+1)*r ∈ Set.range (Int.cast : ℤ→ℝ) ↔ q ∣ m+1) (x : ℝ) :
    fullCenterProfile r x = -denomProfile (q:ℝ) cosTailErrorProfile x := by
  let f (k : ℕ) := centerProfileWeight r k * cosTailErrorProfile (((k:ℝ)+1)*x)
  let d (k : ℕ) := q*(k+1)-1
  have hd (k : ℕ) : d k+1=q*(k+1) := by
    unfold d
    have h : 0<q*(k+1) := Nat.mul_pos hq (Nat.succ_pos _)
    omega
  have hinj : Function.Injective d := by
    intro k l h
    have he : q*(k+1)=q*(l+1) := by rw [← hd k,← hd l,h]
    exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hq he)
  have hsup : Function.support f ⊆ Set.range d := by
    intro k hk
    have hr : ((k:ℝ)+1)*r ∈ Set.range (Int.cast : ℤ→ℝ) := by
      by_contra h
      apply hk
      dsimp [f,centerProfileWeight]
      rw [if_neg h,zero_mul]
    obtain ⟨l,hl⟩ := (hc k).mp hr
    have hl0 : 0<l := by
      by_contra! h
      have hz : l=0 := by omega
      rw [hz,mul_zero] at hl
      omega
    refine ⟨l-1,?_⟩
    have he := hd (l-1)
    rw [show l-1+1=l by omega,← hl] at he
    omega
  have hre := hinj.tsum_eq hsup
  unfold fullCenterProfile denomProfile
  change -(∑' k,f k) = _
  rw [← hre]
  congr 1
  apply tsum_congr
  intro k
  have hres : ((d k:ℝ)+1)*r ∈ Set.range (Int.cast : ℤ→ℝ) :=
    (hc (d k)).mpr ⟨k+1,hd k⟩
  have he : (d k:ℝ)+1=(q:ℝ)*((k:ℝ)+1) := by exact_mod_cast hd k
  unfold f centerProfileWeight
  rw [if_pos hres]
  unfold sineWeight rawDenomCoeff
  rw [he]
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hk1 : (1:ℝ)≤(k:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hb : 0<4*((q:ℝ)*((k:ℝ)+1))^2-1 := by
    nlinarith [one_le_mul_of_one_le_of_one_le hq1 hk1]
  field_simp [Real.pi_ne_zero,hb.ne']

theorem resonant_centerProfile_mass_tendsto (p : ℝ) (hp : 1<p) (r : ℝ) (q : ℕ)
    (hq : 0<q) (hc : ∀m : ℕ, ((m:ℝ)+1)*r ∈ Set.range (Int.cast : ℤ→ℝ) ↔ q ∣ m+1) :
    Tendsto (fun M : ℕ => powerMass p (centeredPrefixProfile M r)) atTop
      (𝓝 (actualDenominatorMass p (q:ℝ))) := by
  have h := centeredPrefixProfile_mass_tendsto p hp r
  have he : powerMass p (fullCenterProfile r) = actualDenominatorMass p (q:ℝ) := by
    unfold powerMass actualDenominatorMass
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change |fullCenterProfile r x|^p=|denomProfile (q:ℝ) cosTailErrorProfile x|^p
    rw [resonant_centerProfile_eq_denom r q hq hc,abs_neg]
  simpa only [he] using h

theorem resonant_centerWeight_sum_bound (r : ℝ) (q : ℕ) (hq : 0<q) (hc : ∀m : ℕ, ((m:ℝ)+1)*r ∈ Set.range (Int.cast : ℤ→ℝ) ↔ q ∣ m+1) :
    (∑' k,centerProfileWeight r k) ≤ (2*Real.pi/9)/(q:ℝ)^2 := by
  let w := centerProfileWeight r
  let d (k : ℕ) := q*(k+1)-1
  have hd (k : ℕ) : d k+1=q*(k+1) := by
    unfold d
    have h : 0<q*(k+1) := Nat.mul_pos hq (Nat.succ_pos _)
    omega
  have hinj : Function.Injective d := by
    intro k l h
    have he : q*(k+1)=q*(l+1) := by rw [← hd k,← hd l,h]
    exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hq he)
  have hsup : Function.support w ⊆ Set.range d := by
    intro k hk
    have hr : ((k:ℝ)+1)*r ∈ Set.range (Int.cast : ℤ→ℝ) := by
      by_contra h
      apply hk
      dsimp [w,centerProfileWeight]
      rw [if_neg h]
    obtain ⟨l,hl⟩ := (hc k).mp hr
    have hl0 : 0<l := by
      by_contra! h
      have hz : l=0 := by omega
      rw [hz,mul_zero] at hl
      omega
    refine ⟨l-1,?_⟩
    have he := hd (l-1)
    rw [show l-1+1=l by omega,← hl] at he
    omega
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hre := hinj.tsum_eq hsup
  have he (k:ℕ) : w (d k) = (q:ℝ)⁻¹^2*scaledCoeff (q:ℝ) k := by
    have hres := (hc (d k)).mpr ⟨k+1,hd k⟩
    have he : (d k:ℝ)+1=(q:ℝ)*((k:ℝ)+1) := by exact_mod_cast hd k
    unfold w centerProfileWeight
    rw [if_pos hres]
    unfold sineWeight scaledCoeff
    rw [he]
    have hk1 : (1:ℝ)≤(k:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) k]
    have hb : 0<4*((q:ℝ)*((k:ℝ)+1))^2-1 := by
      nlinarith [one_le_mul_of_one_le_of_one_le hq1 hk1]
    field_simp [Real.pi_ne_zero,hb.ne',hqR.ne']
  change (∑' k,w k) ≤ _
  rw [← hre]
  simp_rw [he,tsum_mul_left]
  have h := (scaledCoeff_summable_bound hq1).2
  calc
    _ ≤ (q:ℝ)⁻¹^2*(2*Real.pi/9) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by field_simp [hqR.ne']

theorem resonant_prefixProfile_mass_upper (p : ℝ) (hp : 1<p) (r : ℝ) (q M : ℕ)
    (hq : 0<q) (hc : ∀m : ℕ, ((m:ℝ)+1)*r ∈ Set.range (Int.cast : ℤ→ℝ) ↔ q ∣ m+1) :
    let C := ‖(cosTailErrorProfile_memLp p hp).toLp cosTailErrorProfile‖
    powerMass p (centeredPrefixProfile M r) ≤
      ((2*Real.pi/9)*C)^p / (q:ℝ)^(2*p+1) := by
  dsimp only
  have hp0 : 0<p := by linarith
  have hq0 : 0<(q:ℝ) := by exact_mod_cast hq
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le⟩
  let K := cosTailErrorProfile
  let hK := cosTailErrorProfile_memLp p hp
  let C := ‖hK.toLp K‖
  let w := centerProfileWeight r
  let f (k : ℕ) : ProfileLp p := w k • kernelFamily K hK k
  let Fm : ProfileLp p := ∑ k ∈ Finset.range M,f k
  have ht : powerMass p (centeredPrefixProfile M r) = ‖Fm‖^p := by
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
    have he : Fm x = ∑ k ∈ Finset.range M,w k*K (((k:ℝ)+1)*x) := by
      change (∑ k ∈ Finset.range M,f k : ProfileLp p) x = _
      rw [hx]
      simp only [Finset.sum_apply,hx']
    rw [he]
  have hC : 0≤C := ENNReal.toReal_nonneg
  have hf (k : ℕ) : ‖f k‖ ≤ w k*(q:ℝ)^(-1/p)*C := by
    change ‖w k • kernelFamily K hK k‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (centerProfileWeight_nonneg r k)]
    classical
    by_cases hr : ((k:ℝ)+1)*r ∈ Set.range (Int.cast : ℤ→ℝ)
    · have hd := (hc k).mp hr
      have h1 : (q:ℝ)≤(k:ℝ)+1 := by
        have hh := Nat.le_of_dvd (Nat.succ_pos k) hd
        exact_mod_cast hh
      have hnorm : ‖kernelFamily K hK k‖ ≤ (q:ℝ)^(-1/p)*C := by
        apply (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hp0).mp
        unfold kernelFamily
        rw [dilatedLp_norm_power hp0 K hK (by positivity),Real.mul_rpow (by positivity) hC,
          ← Real.rpow_mul hq0.le,show -1/p*p=(-1:ℝ) by field_simp,Real.rpow_neg_one]
        exact mul_le_mul_of_nonneg_right ((by simpa only [one_div] using one_div_le_one_div_of_le hq0 h1)) (Real.rpow_nonneg hC _)
      calc
        _ ≤ w k*((q:ℝ)^(-1/p)*C) := mul_le_mul_of_nonneg_left hnorm (centerProfileWeight_nonneg r k)
        _ = _ := by ring
    · dsimp [w,centerProfileWeight]
      rw [if_neg hr,zero_mul,zero_mul,zero_mul]
  have hW : (∑ k ∈ Finset.range M,w k) ≤ (2*Real.pi/9)/(q:ℝ)^2 :=
    ((centerProfileWeight_summable r).sum_le_tsum (Finset.range M)
      (fun k _ => centerProfileWeight_nonneg r k)).trans (resonant_centerWeight_sum_bound r q hq hc)
  have hnorm : ‖Fm‖ ≤ ((2*Real.pi/9)/(q:ℝ)^2)*(q:ℝ)^(-1/p)*C := by
    calc
      _ ≤ ∑ k ∈ Finset.range M,‖f k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range M,w k*(q:ℝ)^(-1/p)*C := Finset.sum_le_sum fun k _ => hf k
      _ = (∑ k ∈ Finset.range M,w k)*(q:ℝ)^(-1/p)*C := by rw [Finset.sum_mul,Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW (by positivity)) hC
  change powerMass p (centeredPrefixProfile M r) ≤ ((2*Real.pi/9)*C)^p/(q:ℝ)^(2*p+1)
  rw [ht]
  have he : ((2*Real.pi/9)/(q:ℝ)^2)*(q:ℝ)^(-1/p)*C =
      ((2*Real.pi/9)*C)*(q:ℝ)^(-2-1/p) := by
    rw [show -2-1/p=(-2:ℝ)+(-1/p) by ring,Real.rpow_add hq0,Real.rpow_neg hq0.le,Real.rpow_two]
    ring
  rw [he] at hnorm
  have h := Real.rpow_le_rpow (norm_nonneg _) hnorm hp0.le
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hq0.le,
    show (-2-1/p)*p=-(2*p+1) by field_simp; ring,Real.rpow_neg hq0.le] at h
  simpa only [div_eq_mul_inv] using h

#print axioms resonant_centerProfile_eq_denom
#print axioms resonant_centerProfile_mass_tendsto
#print axioms resonant_centerWeight_sum_bound
#print axioms resonant_prefixProfile_mass_upper
end SineSquareTail
