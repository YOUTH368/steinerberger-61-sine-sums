/- SPDX-License-Identifier: MIT -/
import SharpActualRationalProfiles

set_option warningAsError true
noncomputable section
open Finset Set
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

def sharpGroupEnvelope (p t : ℝ) : ℝ :=
  (localLpEnvelope p t)^(1/p)

theorem sharpGroupEnvelope_nonneg (p t : ℝ) (hp : 1<p) : 0≤ sharpGroupEnvelope p t :=
  Real.rpow_nonneg (localLpEnvelope_nonneg p t (by linarith)) _

theorem sharpGroupEnvelope_antitone (p : ℝ) (hp : 1<p) (a b : ℝ)
    (ha : 0<a) (hab : a≤b) : sharpGroupEnvelope p b≤ sharpGroupEnvelope p a := by
  unfold sharpGroupEnvelope
  exact Real.rpow_le_rpow (localLpEnvelope_nonneg _ _ (by linarith))
    (localLpEnvelope_antitone_abs p b a hp ha.ne' (by rwa [abs_of_pos ha,abs_of_pos (ha.trans_le hab)]))
    (by positivity)

theorem sharpGroupEnvelope_power (p t : ℝ) (hp : 1<p) : (sharpGroupEnvelope p t)^p=localLpEnvelope p t := by
  have hp0 : 0<p := by linarith
  unfold sharpGroupEnvelope
  rw [←Real.rpow_mul (localLpEnvelope_nonneg p t hp0),show 1/p*p=1 by field_simp,Real.rpow_one]

theorem sharpGroupEnvelope_abs (p t : ℝ) : sharpGroupEnvelope p |t|=sharpGroupEnvelope p t := by
  simp [sharpGroupEnvelope,localLpEnvelope]

theorem sharpGroupEnvelope_tail_bound (n : ℕ) (hn : 0<n) (p t : ℝ) (hp : 1<p)
    (ht : t≠0) (hhalf : |t|≤(n:ℝ)/2) : |cosTailError n (t/(n:ℝ))|≤ sharpGroupEnvelope p |t| := by
  have hp0 : 0<p := by linarith
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  apply (Real.rpow_le_rpow_iff (abs_nonneg _) (sharpGroupEnvelope_nonneg _ _ hp) hp0).mp
  rw [sharpGroupEnvelope_power _ _ hp,show localLpEnvelope p |t|=localLpEnvelope p t by simp [localLpEnvelope]]
  exact cosTailError_scaled_power_bound n hn p hp0 t ht ((div_le_iff₀ hn0).2 (by linarith))

theorem sharpGroupEnvelope_profile_bound (p t : ℝ) (hp : 1<p) (ht : t≠0) :
    |cosTailErrorProfile t|≤ sharpGroupEnvelope p |t| := by
  have hp0 : 0<p := by linarith
  apply (Real.rpow_le_rpow_iff (abs_nonneg _) (sharpGroupEnvelope_nonneg _ _ hp) hp0).mp
  rw [sharpGroupEnvelope_power _ _ hp,show localLpEnvelope p |t|=localLpEnvelope p t by simp [localLpEnvelope]]
  exact cosTailErrorProfile_power_bound p hp0 t ht

def sharpGroupMidpointConst : ℝ := 3+Real.pi^2/24

theorem sharpGroupMidpointConst_ge_two : 2≤ sharpGroupMidpointConst := by
  unfold sharpGroupMidpointConst
  linarith [sq_nonneg Real.pi]

/-- Actual signed per-rational profile difference, and common envelope. -/
theorem sharpRationalActual_profile_bounds (n : ℕ) (hn : 2≤n)
    (hmidpoint : ∀ t : ℝ,t≠0 → |t|≤(n:ℝ)/2 → |cosTailError n (t/(n:ℝ))-cosTailErrorProfile t|≤sharpGroupMidpointConst/(n:ℝ))
    (M : Finset ℕ)
    (w : ℕ→ℝ) (q : ℕ) (hq : 0<q) (hM : ∀ a∈M,0<a)
    (hw : ∀ a∈M,0≤w a) (p y : ℝ) (hp : 1<p) (hy : y≠0) :
    let A := sharpRationalMass M w q
    let J := sharpGroupEnvelope p ((q:ℝ)*|y|)
    |sharpRationalLift n M w q y-sharpRationalLimit M w q y|≤A*(sharpGroupMidpointConst/(n:ℝ)) ∧
    |sharpRationalLift n M w q y|≤A*J ∧ |sharpRationalLimit M w q y|≤A*J := by
  dsimp only
  have hqR : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  have hnR : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hm (a : ℕ) (ha : a∈sharpRationalModes M q) : (q:ℝ)≤(a:ℝ) := by
    obtain ⟨haM,hd⟩ := Finset.mem_filter.mp ha
    exact_mod_cast Nat.le_of_dvd (hM a haM) hd
  have hw' (a : ℕ) (ha : a∈sharpRationalModes M q) : 0≤w a := hw a (Finset.mem_filter.mp ha).1
  have hout (t : ℝ) (ht : (n:ℝ)/2< |t|) :
      |cosTailErrorProfile t|≤ sharpGroupMidpointConst/(n:ℝ) := by
    have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
    have ht1 : 1< |t| := by linarith
    have ht0 : t≠0 := abs_pos.mp (by linarith)
    have h := cosTailErrorProfile_power_bound 1 (by norm_num) t ht0
    rw [Real.rpow_one,localLpEnvelope,if_neg (not_le_of_gt ht1),Real.rpow_neg_one] at h
    calc
      _ ≤ |t|⁻¹ := h
      _ ≤ ((n:ℝ)/2)⁻¹ := (inv_le_inv₀ (abs_pos.mpr ht0) (by positivity)).2 ht.le
      _ = 2/(n:ℝ) := by field_simp [hnR.ne']
      _ ≤ _ := div_le_div_of_nonneg_right sharpGroupMidpointConst_ge_two hnR.le
  have hdiff := SharpGrouping.groupedFinite_difference_bound (sharpRationalModes M q)
    (fun a : ℕ=>(a:ℝ)) w (cosTailError n) cosTailErrorProfile
    hnR (by linarith [sharpGroupMidpointConst_ge_two]) hy
    (fun a ha=>hqR.trans_le (hm a ha)) hw' hmidpoint hout
  have henv := SharpGrouping.groupedFinite_common_envelope (sharpRationalModes M q)
    (fun a : ℕ=>(a:ℝ)) w (cosTailError n) cosTailErrorProfile
    (sharpGroupEnvelope p) hnR hqR hy hm hw'
    (fun t _=>sharpGroupEnvelope_nonneg p t hp) (sharpGroupEnvelope_antitone p hp)
    (fun t ht hh=>sharpGroupEnvelope_tail_bound n (by omega) p t hp ht hh)
    (fun t ht=>sharpGroupEnvelope_profile_bound p t hp ht)
  exact ⟨hdiff,henv.1,henv.2⟩

theorem sharpRationalActual_power_error (n : ℕ) (hn : 2≤n)
    (hmidpoint : ∀ t : ℝ,t≠0 → |t|≤(n:ℝ)/2 → |cosTailError n (t/(n:ℝ))-cosTailErrorProfile t|≤sharpGroupMidpointConst/(n:ℝ))
    (M : Finset ℕ)
    (w : ℕ→ℝ) (q : ℕ) (hq : 0<q) (hM : ∀ a∈M,0<a) (hw : ∀ a∈M,0≤w a)
    (p y : ℝ) (hp : 1<p) (hy : y≠0) :
    let A := sharpRationalMass M w q
    let J := sharpGroupEnvelope p ((q:ℝ)*|y|)
    abs (|sharpRationalLift n M w q y|^p-|sharpRationalLimit M w q y|^p)≤
      p*sharpGroupMidpointConst*A^p*min (J^(p-1)/(n:ℝ)) (J^p) := by
  dsimp only
  obtain ⟨hD,hU,hV⟩ := sharpRationalActual_profile_bounds n hn hmidpoint M w q hq hM hw p y hp hy
  exact SharpGrouping.grouped_power_difference_min hp (sharpRationalMass_nonneg M w q hw)
    (sharpGroupEnvelope_nonneg _ _ hp) (by linarith [sharpGroupMidpointConst_ge_two])
    (by exact_mod_cast (show 0<n by omega)) hU hV hD

#print axioms sharpGroupEnvelope_tail_bound
#print axioms sharpRationalActual_profile_bounds
#print axioms sharpRationalActual_power_error
end SineSquareTail
