/- SPDX-License-Identifier: MIT -/
import QuarticOriginalProgressionGap
import Mathlib.Analysis.SpecificLimits.Basic
set_option warningAsError true
noncomputable section
open Filter
open scoped Topology BigOperators
namespace QuarticProfiniteTransfer

/-- Eventual uniform approximation by convergent real sequences along a common
subsequence proves convergence by completeness, not just nonconvergence of
the original sequence. -/
theorem common_subsequence_limit_of_cutoffs
    (F : ℕ→ℝ) (G : ℕ→ℕ→ℝ) (ε c : ℕ→ℝ) (p : ℕ→ℕ)
    (hp : Tendsto p atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (hcut : ∀ᶠ M in atTop, ∀ᶠ n in atTop, |F n-G M n|≤ε M)
    (hc : ∀ᶠ M in atTop,Tendsto (fun k=>G M (p k)) atTop (𝓝 (c M))) :
    ∃ L : ℝ, Tendsto (fun k=>F (p k)) atTop (𝓝 L) ∧
      ∀ᶠ M in atTop, |L-c M|≤ε M := by
  have hCauchy : CauchySeq (fun k=>F (p k)) := by
    apply Metric.cauchySeq_iff.mpr
    intro η hη
    obtain ⟨M,hMε,hMcut,hMc⟩ := ((hε.eventually_lt_const (by positivity : 0<η/5)).and (hcut.and hc)).exists
    have h1 := hp.eventually hMcut
    have h2 := (Metric.tendsto_nhds.mp hMc) (η/5) (by positivity)
    have h := h1.and h2
    obtain ⟨N,hN⟩ := eventually_atTop.mp h
    refine ⟨N,?_⟩
    intro m hm n hn
    obtain ⟨hFm,hGm⟩ := hN m hm
    obtain ⟨hFn,hGn⟩ := hN n hn
    simp only [Real.dist_eq,abs_lt] at hGm hGn ⊢
    obtain ⟨hm1,hm2⟩ := abs_le.mp hFm
    obtain ⟨hn1,hn2⟩ := abs_le.mp hFn
    constructor <;> linarith
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨L,hL,?_⟩
  filter_upwards [hcut,hc] with M hM hcM
  exact le_of_tendsto ((hL.sub hcM).abs) (hp.eventually hM)

theorem factorial_quotient_tendsto (M:ℕ) :
    Tendsto (fun k=>Nat.factorial k/Nat.factorial M) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [factorial_tendsto_atTop.eventually (eventually_ge_atTop (b*Nat.factorial M))] with k hk
  exact (Nat.le_div_iff_mul_le (Nat.factorial_pos M)).mpr hk

theorem factorial_zero_residue_limit (G:ℕ→ℝ) (M:ℕ) (c:ℝ)
    (h : Tendsto (fun k=>G ((2*Nat.factorial M)*k)) atTop (𝓝 c)) :
    Tendsto (fun k=>G (2*Nat.factorial k)) atTop (𝓝 c) := by
  apply (h.comp (factorial_quotient_tendsto M)).congr'
  filter_upwards [eventually_ge_atTop M] with k hk
  change G ((2*Nat.factorial M)*(Nat.factorial k/Nat.factorial M))=G (2*Nat.factorial k)
  congr 1
  rw [mul_assoc,mul_comm (Nat.factorial M),Nat.div_mul_cancel (Nat.factorial_dvd_factorial hk)]

theorem factorial_last_residue_limit (G:ℕ→ℝ) (M:ℕ) (c:ℝ)
    (h : Tendsto (fun k=>G ((2*Nat.factorial M)*k+(2*Nat.factorial M-1))) atTop (𝓝 c)) :
    Tendsto (fun k=>G (2*Nat.factorial k-1)) atTop (𝓝 c) := by
  have hq := (tendsto_sub_atTop_nat 1).comp (factorial_quotient_tendsto M)
  apply (h.comp hq).congr'
  filter_upwards [eventually_ge_atTop M, (factorial_quotient_tendsto M).eventually (eventually_ge_atTop 1)] with k hk hqk
  change G ((2*Nat.factorial M)*(Nat.factorial k/Nat.factorial M-1)+(2*Nat.factorial M-1))=G (2*Nat.factorial k-1)
  congr 1
  have hmul : (2*Nat.factorial M)*(Nat.factorial k/Nat.factorial M)=2*Nat.factorial k := by
    rw [mul_assoc,mul_comm (Nat.factorial M),Nat.div_mul_cancel (Nat.factorial_dvd_factorial hk)]
  have hQ : 0<2*Nat.factorial M := by positivity
  have hh : 2*Nat.factorial M * (Nat.factorial k/Nat.factorial M-1) + 2*Nat.factorial M = 2*Nat.factorial k := by
    rw [←Nat.mul_succ,show (Nat.factorial k/Nat.factorial M-1).succ=Nat.factorial k/Nat.factorial M by omega,hmul]
  omega

end QuarticProfiniteTransfer
namespace SineResonance
open SineSquareTail SineMovingRing SingleModeSuperquadratic

/-- The full actual scaled quartic raw max-BL norm has two distinct honest
finite subsequential limits along twice the factorial and one less than
twice the factorial. The limits inherit the cutoff-independent gap. -/
theorem actualOriginalQuartic_factorial_limits :
    ∃ A B : ℝ, δ₄ sharpFourierWeight≤A-B ∧
      Tendsto (fun k:ℕ=>((2*Nat.factorial k:ℕ):ℝ)*powerMeasureBLNorm
        (actualFinitePowerMeasure (2*Nat.factorial k) 4) (actualAtomPowerMeasure 4) 2) atTop (𝓝 A) ∧
      Tendsto (fun k:ℕ=>((2*Nat.factorial k-1:ℕ):ℝ)*powerMeasureBLNorm
        (actualFinitePowerMeasure (2*Nat.factorial k-1) 4) (actualAtomPowerMeasure 4) 2) atTop (𝓝 B) := by
  let S := sharpPositivePrefix
  let b := sharpFourierWeight
  let Q (M : ℕ) := 2*Nat.factorial M
  let F := originalQuarticScaledBL
  let G (M n : ℕ) := finiteQuarticRawMaxBL (S M) b (Q M) n
  let I (M : ℕ) := ∑ r∈rationalGrid (Q M),gridFirstMoment (S M) b (Q M) 4 r
  let c (M : ℕ) := LPOptimal false (rationalGrid (Q M)) (gridMassCorrection (S M) b (Q M) 0 4) (I M)
  let d (M : ℕ) := LPOptimal false (rationalGrid (Q M)) (gridMassCorrection (S M) b (Q M) (Q M-1) 4) (I M)
  let ε := quarticMajorantTail quarticActualMajorant
  let p (k:ℕ) := 2*Nat.factorial k
  let q (k:ℕ) := 2*Nat.factorial k-1
  have hp : Tendsto p atTop atTop := by
    apply tendsto_atTop_mono _ factorial_tendsto_atTop
    intro k
    unfold p
    omega
  have hq : Tendsto q atTop atTop := (tendsto_sub_atTop_nat 1).comp hp
  have hQ (M : ℕ) : 0<Q M := by unfold Q; positivity
  have hS (M m : ℕ) (hm : m∈S M) : 0 < m := (sharpPositivePrefix_mem M m).1 hm |>.1
  have hdiv (M m : ℕ) (hm : m∈S M) : m∣Q M := by
    obtain ⟨hm0,hmM⟩ := (sharpPositivePrefix_mem M m).1 hm
    exact (Nat.dvd_factorial hm0 hmM).trans (Nat.dvd_mul_left _ _)
  have hcut : ∀ᶠ M in atTop,∀ᶠ n in atTop, |F n-G M n|≤ε M := by
    apply Eventually.of_forall
    intro M
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    exact actualOriginalQuartic_BL_cutoff M n hn
  have hc : ∀ᶠ M in atTop,Tendsto (fun k=>G M (p k)) atTop (𝓝 (c M)) := by
    apply Eventually.of_forall
    intro M
    apply QuarticProfiniteTransfer.factorial_zero_residue_limit (G M) M
    simpa only [G,c,I,add_zero] using actual_finite_quartic_maxBL_progression_limit
      (S M) b (Q M) 0 (hQ M) (hS M) (hdiv M)
  have hd : ∀ᶠ M in atTop,Tendsto (fun k=>G M (q k)) atTop (𝓝 (d M)) := by
    apply Eventually.of_forall
    intro M
    apply QuarticProfiniteTransfer.factorial_last_residue_limit (G M) M
    exact actual_finite_quartic_maxBL_progression_limit (S M) b (Q M) (Q M-1) (hQ M) (hS M) (hdiv M)
  have hgap : ∀ᶠ M in atTop,δ₄ b≤c M-d M := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with M hM
    exact actual_quartic_grid_max_LP_gap_quantitative (S M) b (Nat.factorial M)
      (Nat.factorial_pos M) (hS M) (fun m _=>(positive_sharpFourierWeight m).le)
      ((sharpPositivePrefix_mem M 1).2 ⟨by norm_num,by omega⟩)
      ((sharpPositivePrefix_mem M 2).2 ⟨by norm_num,hM⟩)
      (positive_sharpFourierWeight 1) (positive_sharpFourierWeight 2)
  have hε : Tendsto ε atTop (𝓝 0) := actualQuartic_full_scaled_cutoff_tail_tendsto
  obtain ⟨A,hA,hAcl⟩ := QuarticProfiniteTransfer.common_subsequence_limit_of_cutoffs F G ε c p hp hε hcut hc
  obtain ⟨B,hB,hBcl⟩ := QuarticProfiniteTransfer.common_subsequence_limit_of_cutoffs F G ε d q hq hε hcut hd
  have hgap' : ∀ᶠ M in atTop,δ₄ b≤A-B+2*ε M := by
    filter_upwards [hgap,hAcl,hBcl] with M hga ha hb
    obtain ⟨ha1,ha2⟩ := abs_le.mp ha
    obtain ⟨hb1,hb2⟩ := abs_le.mp hb
    linarith
  have hlim : Tendsto (fun M=>A-B+2*ε M) atTop (𝓝 (A-B)) := by
    simpa only [mul_zero,add_zero] using (hε.const_mul 2).const_add (A-B)
  refine ⟨A,B,ge_of_tendsto hlim hgap',?_,?_⟩
  · apply hA.congr'
    filter_upwards [hp.eventually (eventually_ge_atTop (2:ℕ))] with k hk
    exact originalQuarticScaledBL_eq_measure _ hk
  · apply hB.congr'
    filter_upwards [hq.eventually (eventually_ge_atTop (2:ℕ))] with k hk
    exact originalQuarticScaledBL_eq_measure _ hk

#print axioms QuarticProfiniteTransfer.common_subsequence_limit_of_cutoffs
#print axioms QuarticProfiniteTransfer.factorial_zero_residue_limit
#print axioms QuarticProfiniteTransfer.factorial_last_residue_limit
#print axioms actualOriginalQuartic_factorial_limits
end SineResonance
