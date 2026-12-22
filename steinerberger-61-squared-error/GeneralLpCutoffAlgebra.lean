/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
set_option warningAsError true
noncomputable section
namespace SineSquareTail

/-- Elementary explicit algebra that turns five cutoff-term estimates into a
single error rate. Independent of graph / measure-theoretic imports. -/
theorem weakRate_combine_cutoff_terms (p M n R Q G L B S U K : ℝ)
    (hp : 1<p) (hM : 1≤M) (hn : 0<n) (hR : 1≤R) (hQ : 0≤Q)
    (hG : 0≤G) (hL : 0≤L) (hB : 0<B) (hS : 0≤S) (hU : 0≤U) (hK : 0≤K)
    (ht1 : M^4*R^3/n≤Q) (ht2 : M^2*R^(1-p)≤Q)
    (ht3 : M^(2*p)*n^(1-p)≤Q) (ht4 : M^2*R/n≤Q)
    (ht5 : 1/M≤2*Q) :
    let ε := B*(K*(M*R)^2/n+2*M/n)
    let A := G*p*B^(p-1)*ε
    let D := L*(R/n)*B^p
    let C := p*B^p*(K+2)
    M^2*(A*(2*R)+(A+D)*S+(2*G*B^p)*(2*R^(1-p)/(p-1)))+
      n*G*((8*B)*(M^2/n))^p+2*(G*p*U*(3*U)^(p-1))/(2*M+1) ≤
      (C*(2+S)+B^p*S+4*B^p/(p-1)+(8*B)^p+2*p*U*(3*U)^(p-1))*(G+L)*Q := by
  let ε := B*(K*(M*R)^2/n+2*M/n)
  let A := G*p*B^(p-1)*ε
  let D := L*(R/n)*B^p
  let C := p*B^p*(K+2)
  have hp0 : 0<p := by linarith
  have hM0 : 0<M := by linarith
  have hR0 : 0≤R := by linarith
  have hC : 0≤C := by dsimp [C];positivity
  have hMR : M≤M^2*R^2 := by
    calc
      _ ≤ M^2 := by simpa only [pow_two] using le_mul_of_one_le_right hM0.le hM
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by nlinarith [sq_nonneg (R-1)])
  have hε : ε≤B*(K+2)*(M^2*R^2/n) := by
    dsimp [ε]
    rw [mul_pow]
    calc
      _ ≤ B*(K*(M^2*R^2)/n+2*(M^2*R^2)/n) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMR (by norm_num)) hn.le)) hB.le
      _ = _ := by ring
  have hBpow : B^(p-1)*B=B^p := by
    calc
      _ = B^(p-1)*B^(1:ℝ) := by rw [Real.rpow_one]
      _ = B^((p-1)+1) := (Real.rpow_add hB _ _).symm
      _ = _ := by congr 1;ring
  have hA : A≤G*C*(M^2*R^2/n) := by
    have h := mul_le_mul_of_nonneg_left hε (show 0≤G*p*B^(p-1) by positivity)
    change G*p*B^(p-1)*ε≤_ at h
    unfold A C
    calc
      _ ≤ G*p*B^(p-1)*(B*(K+2)*(M^2*R^2/n)) := h
      _ = G*p*(B^(p-1)*B)*(K+2)*(M^2*R^2/n) := by ring
      _ = _ := by rw [hBpow];ring
  have hmain : M^2*A*(2*R+S) ≤ G*C*(2+S)*Q := by
    have hfac : 2*R+S≤(2+S)*R := by nlinarith [mul_nonneg hS (sub_nonneg.mpr hR)]
    calc
      _ ≤ M^2*(G*C*(M^2*R^2/n))*((2+S)*R) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hA (by positivity)) hfac (by positivity) (by positivity)
      _ = G*C*(2+S)*(M^4*R^3/n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht1 (by positivity)
  have htest : M^2*D*S ≤ L*B^p*S*Q := by
    calc
      _ = L*B^p*S*(M^2*R/n) := by dsimp [D];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht4 (by positivity)
  have htail : M^2*(2*G*B^p)*(2*R^(1-p)/(p-1)) ≤ G*(4*B^p/(p-1))*Q := by
    calc
      _ = G*(4*B^p/(p-1))*(M^2*R^(1-p)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht2 (by positivity)
  have hoff : n*G*((8*B)*(M^2/n))^p ≤ G*(8*B)^p*Q := by
    rw [Real.mul_rpow (by positivity) (by positivity),Real.div_rpow (by positivity) hn.le,
      show (M^2)^p=M^(2*p) by rw [← Real.rpow_natCast,← Real.rpow_mul hM0.le];norm_num,
      div_eq_mul_inv,← Real.rpow_neg hn.le]
    have hNpow : n*n^(-p)=n^(1-p) := by rw [Real.rpow_sub hn,Real.rpow_one,Real.rpow_neg hn.le,div_eq_mul_inv]
    calc
      _ = G*(8*B)^p*(M^(2*p)*(n*n^(-p))) := by ring
      _ = G*(8*B)^p*(M^(2*p)*n^(1-p)) := by rw [hNpow]
      _ ≤ _ := mul_le_mul_of_nonneg_left ht3 (by positivity)
  have htrunc : 2*(G*p*U*(3*U)^(p-1))/(2*M+1) ≤ G*(2*p*U*(3*U)^(p-1))*Q := by
    have hJ : 2/(2*M+1)≤1/M := (div_le_div_iff₀ (by positivity) hM0).2 (by linarith)
    calc
      _ = (G*p*U*(3*U)^(p-1))*(2/(2*M+1)) := by ring
      _ ≤ (G*p*U*(3*U)^(p-1))*(1/M) := mul_le_mul_of_nonneg_left hJ (by positivity)
      _ ≤ (G*p*U*(3*U)^(p-1))*(2*Q) := mul_le_mul_of_nonneg_left ht5 (by positivity)
      _ = _ := by ring
  change M^2*(A*(2*R)+(A+D)*S+(2*G*B^p)*(2*R^(1-p)/(p-1)))+
      n*G*((8*B)*(M^2/n))^p+2*(G*p*U*(3*U)^(p-1))/(2*M+1) ≤_
  calc
    _ = M^2*A*(2*R+S)+M^2*D*S+M^2*(2*G*B^p)*(2*R^(1-p)/(p-1))+
      n*G*((8*B)*(M^2/n))^p+2*(G*p*U*(3*U)^(p-1))/(2*M+1) := by ring
    _ ≤ G*C*(2+S)*Q+L*B^p*S*Q+G*(4*B^p/(p-1))*Q+G*(8*B)^p*Q+G*(2*p*U*(3*U)^(p-1))*Q :=
      add_le_add (add_le_add (add_le_add (add_le_add hmain htest) htail) hoff) htrunc
    _ ≤ (G+L)*C*(2+S)*Q+(G+L)*B^p*S*Q+(G+L)*(4*B^p/(p-1))*Q+
      (G+L)*(8*B)^p*Q+(G+L)*(2*p*U*(3*U)^(p-1))*Q := by
      have hGL : G≤G+L := by linarith
      have hLG : L≤G+L := by linarith
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGL hC) (by linarith : 0≤2+S)) hQ
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLG (Real.rpow_nonneg hB.le p)) hS) hQ
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGL (by positivity : 0≤4*B^p/(p-1))) hQ
      have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGL (Real.rpow_nonneg (by positivity : 0≤8*B) p)) hQ
      have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGL (by positivity : 0≤2*p*U*(3*U)^(p-1))) hQ
      exact add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5
    _ = _ := by ring

#print axioms weakRate_combine_cutoff_terms
end SineSquareTail
