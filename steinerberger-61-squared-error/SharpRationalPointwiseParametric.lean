/- SPDX-License-Identifier: MIT -/
import SharpRationalConditionalBounds
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

theorem sharpGroupEnvelope_near (p t : ℝ) (hp : 1<p) (ht : t≠0) (h1 : |t|≤1) :
    1≤ sharpGroupEnvelope p t ∧
      (sharpGroupEnvelope p t)^p≤(logSinRateConst+2*p)^p*|t|^(-(1/2):ℝ) := by
  refine ⟨?_,?_⟩
  · unfold sharpGroupEnvelope
    exact Real.one_le_rpow (localLpEnvelope_ge_one p t hp ht h1) (by positivity)
  · rw [sharpGroupEnvelope_power p t hp,localLpEnvelope,if_pos h1]

theorem sharpGroupEnvelope_far (p t : ℝ) (hp : 1<p) (ht : 1< |t|) :
    sharpGroupEnvelope p t= |t|⁻¹ := by
  have hp0 : 0<p := by linarith
  unfold sharpGroupEnvelope localLpEnvelope
  rw [if_neg (not_le_of_gt ht),←Real.rpow_mul (abs_nonneg t),
    show -p*(1/p)=(-1:ℝ) by field_simp,Real.rpow_neg_one]

def sharpProfileRate (p n : ℝ) : ℝ :=
  if p<2 then n^(1-p) else n⁻¹

def sharpProfileConst (p : ℝ) : ℝ :=
  2*(2*(logSinRateConst+2*p)^p+1/|2-p|+1/(p-1))

theorem sharpRationalWeightedProfile_pointwise (n : ℕ) (hn : 2≤n)
    (hmidpoint : ∀ t : ℝ,t≠0 → |t|≤(n:ℝ)/2 → |cosTailError n (t/(n:ℝ))-cosTailErrorProfile t|≤sharpGroupMidpointConst/(n:ℝ))
    (M : Finset ℕ)
    (w : ℕ→ℝ) (q : ℕ) (hq : 0<q) (hM : ∀ a∈M,0<a) (hw : ∀ a∈M,0≤w a)
    (p : ℝ) (hp : 1<p) (K : ℝ→ℝ)
    (hK : ∀ t≠0, min ((sharpGroupEnvelope p t)^(p-1)/(n:ℝ)) ((sharpGroupEnvelope p t)^p)≤K t ∧
      min 1 (|t|/(n:ℝ))*(sharpGroupEnvelope p t)^p≤K t)
    (ψ : ℝ→ℝ) (G L : ℝ) (hG : 0≤G) (hL : 0≤L)
    (hb : ∀ x,|ψ x|≤G) (hLip : ∀ x z,|ψ x-ψ z|≤L*|x-z|)
    (r y : ℝ) (hy : y≠0) :
    abs (ψ (r+y/(n:ℝ))*|sharpRationalLift n M w q y|^p-ψ r*|sharpRationalLimit M w q y|^p)≤
      (G*p*sharpGroupMidpointConst+2*G+L)*(sharpRationalMass M w q)^p*
        K ((q:ℝ)*y) := by
  let A := sharpRationalMass M w q
  let t := (q:ℝ)*y
  let J := sharpGroupEnvelope p t
  let U := sharpRationalLift n M w q y
  let V := sharpRationalLimit M w q y
  have hqR : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have ht : t≠0 := mul_ne_zero hqR.ne' hy
  have hnR : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hn0 : 0<(n:ℝ) := by linarith
  have hD : 0≤logSinRateConst+2*p := by linarith [logSinRateConst_nonneg]
  have hA : 0≤A := sharpRationalMass_nonneg M w q hw
  have hJ : 0≤J := sharpGroupEnvelope_nonneg p t hp
  have hJ_eq : sharpGroupEnvelope p ((q:ℝ)*|y|)=J := by
    rw [show (q:ℝ)*|y|= |t| by dsimp [t];rw [abs_mul,abs_of_pos hqR],sharpGroupEnvelope_abs]
  have h := sharpRationalActual_power_error n hn hmidpoint M w q hq hM hw p y hp hy
  dsimp only at h
  rw [hJ_eq] at h
  have hV := (sharpRationalActual_profile_bounds n hn hmidpoint M w q hq hM hw p y hp hy).2.2
  rw [hJ_eq] at hV
  have hVm : |V|^p≤A^p*J^p := by
    rw [←Real.mul_rpow hA hJ]
    exact Real.rpow_le_rpow (abs_nonneg _) hV (by linarith)
  have hψdiff : |ψ (r+y/(n:ℝ))-ψ r|≤(2*G+L)*min 1 (|t|/(n:ℝ)) := by
    have h1 : |ψ (r+y/(n:ℝ))-ψ r|≤2*G := by
      calc
        _ ≤ |ψ (r+y/(n:ℝ))|+|ψ r| := abs_sub _ _
        _ ≤ _ := by linarith [hb (r+y/(n:ℝ)),hb r]
    have h2 : |ψ (r+y/(n:ℝ))-ψ r|≤L*(|t|/(n:ℝ)) := by
      calc
        _ ≤ L*|(r+y/(n:ℝ))-r| := hLip _ _
        _ = L*(|y|/(n:ℝ)) := by rw [show r+y/(n:ℝ)-r=y/(n:ℝ) by ring,abs_div,abs_of_pos hn0]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hL
          apply div_le_div_of_nonneg_right _ hn0.le
          rw [show |t|=(q:ℝ)*|y| by dsimp [t];rw [abs_mul,abs_of_pos hqR]]
          exact le_mul_of_one_le_left (abs_nonneg _) hq1
    rw [mul_min_of_nonneg _ _ (by linarith : 0≤2*G+L),mul_one]
    refine le_min (h1.trans (by linarith)) (h2.trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  let H := K t
  have hm := hK t ht
  have hP : 0≤p*sharpGroupMidpointConst*A^p := by
    have hC := sharpGroupMidpointConst_ge_two
    positivity
  have hC : 0≤2*G+L := by linarith
  have hmin : 0≤min 1 (|t|/(n:ℝ)) := by positivity
  change abs (ψ (r+y/(n:ℝ))*|U|^p-ψ r*|V|^p)≤_
  calc
    _ = |ψ (r+y/(n:ℝ))*(|U|^p-|V|^p)+(ψ (r+y/(n:ℝ))-ψ r)*|V|^p| := by
      congr 1
      ring
    _ ≤ |ψ (r+y/(n:ℝ))| * abs (|U|^p-|V|^p)+
        |ψ (r+y/(n:ℝ))-ψ r| * |V|^p := by
      have he := abs_add_le (ψ (r+y/(n:ℝ))*(|U|^p-|V|^p))
        ((ψ (r+y/(n:ℝ))-ψ r)*|V|^p)
      rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤ |V|^p)] at he
      exact he
    _ ≤ G*(p*sharpGroupMidpointConst*A^p*min (J^(p-1)/(n:ℝ)) (J^p))+
        ((2*G+L)*min 1 (|t|/(n:ℝ)))*(A^p*J^p) := by
      exact add_le_add (mul_le_mul (hb _) h (abs_nonneg _) hG)
        (mul_le_mul hψdiff hVm (by positivity) (mul_nonneg hC hmin))
    _ = G*(p*sharpGroupMidpointConst*A^p)*min (J^(p-1)/(n:ℝ)) (J^p)+
        ((2*G+L)*A^p)*(min 1 (|t|/(n:ℝ))*J^p) := by ring
    _ ≤ G*(p*sharpGroupMidpointConst*A^p)*H+((2*G+L)*A^p)*H :=
      add_le_add (mul_le_mul_of_nonneg_left hm.1 (mul_nonneg hG hP))
        (mul_le_mul_of_nonneg_left hm.2 (by positivity))
    _ = _ := by unfold H A t;ring

#print axioms sharpRationalWeightedProfile_pointwise
end SineSquareTail
