/- SPDX-License-Identifier: MIT -/
import QuarticProfiniteTransfer
import Mathlib.Analysis.SpecificLimits.Basic
set_option warningAsError true
noncomputable section
open Filter
open scoped Topology BigOperators
namespace QuarticProfiniteTransfer

/-- A divergent integer sequence whose residues eventually equal j inherits
the limit of the corresponding arithmetic progression. -/
theorem stabilized_residue_limit (G:ℕ→ℝ) (p:ℕ→ℕ) (Q j:ℕ) (c:ℝ)
    (hQ:0<Q) (hp:Tendsto p atTop atTop)
    (hres:∀ᶠ k in atTop,p k % Q=j)
    (hlim:Tendsto (fun k=>G (Q*k+j)) atTop (𝓝 c)) :
    Tendsto (fun k=>G (p k)) atTop (𝓝 c) := by
  have hdiv : Tendsto (fun k=>p k / Q) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [hp.eventually (eventually_ge_atTop (b*Q))] with k hk
    exact (Nat.le_div_iff_mul_le hQ).mpr hk
  apply (hlim.comp hdiv).congr'
  filter_upwards [hres] with k hk
  change G (Q*(p k/Q)+j)=G (p k)
  congr 1
  rw [←hk,add_comm,Nat.mod_add_div]

def modulus (M:ℕ) : ℕ := 2*Nat.factorial M

/-- An element of the inverse limit of all finite residue grids. -/
def CompatibleResidues (r:ℕ→ℕ) : Prop :=
  (∀ M,r M<modulus M) ∧ ∀ M N, M≤N → r N % modulus M=r M

def representative (r:ℕ→ℕ) (k:ℕ) : ℕ := modulus k*(k+1)+r k

theorem modulus_pos (M:ℕ) : 0<modulus M := by unfold modulus; positivity

theorem modulus_dvd {M N:ℕ} (h: M≤N) : modulus M ∣ modulus N := by
  unfold modulus
  exact Nat.mul_dvd_mul_left 2 (Nat.factorial_dvd_factorial h)

theorem representative_tendsto (r:ℕ→ℕ) :
    Tendsto (representative r) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro k
  have hp := modulus_pos k
  unfold representative
  exact (Nat.le_succ k).trans ((Nat.le_mul_of_pos_left (k+1) hp).trans (Nat.le_add_right _ _))

theorem representative_residue (r:ℕ→ℕ) (hr:CompatibleResidues r) (M:ℕ) :
    ∀ᶠ k in atTop, representative r k % modulus M=r M := by
  filter_upwards [eventually_ge_atTop M] with k hk
  unfold representative
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd (modulus_dvd hk), zero_mul,Nat.zero_mod,zero_add]
  rw [Nat.mod_mod]
  exact hr.2 M k hk

end QuarticProfiniteTransfer

#print axioms QuarticProfiniteTransfer.stabilized_residue_limit
#print axioms QuarticProfiniteTransfer.representative_residue
