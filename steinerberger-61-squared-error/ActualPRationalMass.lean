/- SPDX-License-Identifier: MIT -/
import ActualPCenterMass
import ActualPDenominatorPlus
set_option warningAsError true
noncomputable section
open MeasureTheory Filter Topology
open scoped Topology
namespace SineSquareTail
open SineGeneralP Stein61Fourier

theorem natural_rational_mode_resonant_iff (a q m : ℕ) (hq : 0<q) (hc : q.Coprime a) :
    ((m:ℝ)+1)*((a:ℝ)/(q:ℝ)) ∈ Set.range (Int.cast : ℤ→ℝ) ↔ q ∣ m+1 := by
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  constructor
  · rintro ⟨z,hz⟩
    have he : (z:ℝ)*(q:ℝ) = ((m:ℝ)+1)*(a:ℝ) := by
      calc
        _ = (((m:ℝ)+1)*((a:ℝ)/(q:ℝ)))*(q:ℝ) := by rw [hz]
        _ = _ := by field_simp [hqR.ne']
    have hi : z*(q:ℤ)=((m:ℤ)+1)*(a:ℤ) := by exact_mod_cast he
    have hdi : (q:ℤ) ∣ ((m:ℤ)+1)*(a:ℤ) := ⟨z, by rw [← hi,mul_comm]⟩
    have hd : q ∣ (m+1)*a := by exact_mod_cast hdi
    apply hc.dvd_of_dvd_mul_left
    simpa only [mul_comm] using hd
  · rintro ⟨k,hk⟩
    refine ⟨(k*a:ℕ),?_⟩
    have he : (m:ℝ)+1=(q:ℝ)*(k:ℝ) := by exact_mod_cast hk
    push_cast
    rw [he]
    field_simp [hqR.ne']

theorem rational_centerProfile_eq_denom (a q : ℕ) (hq : 0<q) (hc : q.Coprime a) (x : ℝ) :
    fullCenterProfile ((a:ℝ)/(q:ℝ)) x = -denomProfile (q:ℝ) cosTailErrorProfile x := by
  let r := (a:ℝ)/(q:ℝ)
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
    obtain ⟨l,hl⟩ := (natural_rational_mode_resonant_iff a q k hq hc).mp hr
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
    (natural_rational_mode_resonant_iff a q (d k) hq hc).mpr ⟨k+1,hd k⟩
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

theorem rational_centerProfile_mass_tendsto (p : ℝ) (hp : 1<p) (a q : ℕ)
    (hq : 0<q) (hc : q.Coprime a) :
    Tendsto (fun M : ℕ => powerMass p (centeredPrefixProfile M ((a:ℝ)/(q:ℝ)))) atTop
      (𝓝 (actualDenominatorMass p (q:ℝ))) := by
  have h := centeredPrefixProfile_mass_tendsto p hp ((a:ℝ)/(q:ℝ))
  have he : powerMass p (fullCenterProfile ((a:ℝ)/(q:ℝ))) = actualDenominatorMass p (q:ℝ) := by
    unfold powerMass actualDenominatorMass
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change |fullCenterProfile ((a:ℝ)/(q:ℝ)) x|^p=|denomProfile (q:ℝ) cosTailErrorProfile x|^p
    rw [rational_centerProfile_eq_denom a q hq hc,abs_neg]
  simpa only [he] using h

#print axioms natural_rational_mode_resonant_iff
#print axioms rational_centerProfile_eq_denom
#print axioms rational_centerProfile_mass_tendsto
end SineSquareTail
