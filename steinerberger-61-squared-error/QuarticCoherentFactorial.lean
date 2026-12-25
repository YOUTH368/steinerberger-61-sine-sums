/- SPDX-License-Identifier: MIT -/
import QuarticResidueCompactness
set_option warningAsError true
noncomputable section
open Filter Set Finset
open scoped Topology BigOperators
namespace QuarticProfiniteTransfer
 def coherentNatR43 (n:ℕ) : CoherentGrid := ⟨residueGrid n, by
  intro M N h
  exact Nat.mod_mod_of_dvd _ (modulus_dvd h)⟩

/-- The reflected zero residue is coherent across the factorial grids. -/
theorem modulus_last_mod {M N : ℕ} (h: M≤N) :
    (modulus N-1) % modulus M=modulus M-1 := by
  obtain ⟨u,hu⟩ := modulus_dvd h
  have hMp := modulus_pos M
  have hNp := modulus_pos N
  have hup : 0<u := by
    by_contra! hn
    have hu0 : u=0 := by omega
    rw [hu,hu0,mul_zero] at hNp
    omega
  have he : modulus M*(u-1)+modulus M=modulus N := by
    rw [←Nat.mul_succ,show (u-1).succ=u by omega,←hu]
  have hEq : modulus N-1=modulus M*(u-1)+(modulus M-1) := by omega
  have hlt : modulus M-1 < modulus M := by omega
  rw [hEq,Nat.mul_add_mod,Nat.mod_eq_of_lt hlt]

def coherentGridLast : CoherentGrid :=
  coherentOfResidues (fun M=>modulus M-1)
    ⟨fun M=>by change modulus M-1 < modulus M; have hm:=modulus_pos M; omega,fun _ _ h=>modulus_last_mod h⟩

theorem coherentGridLast_residues (M:ℕ) :
    coherentGridLast.residues M=modulus M-1 := rfl

/-- All coordinate residues eventually stabilize, hence convergence in
the actual compact inverse-limit topology. -/
theorem coherentNatR43_tendsto_of_residue (p:ℕ→ℕ) (a:CoherentGrid)
    (hres:∀ M,∀ᶠ k in atTop,p k % modulus M=a.residues M) :
    Tendsto (fun k=>coherentNatR43 (p k)) atTop (𝓝 a) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro M
  apply tendsto_const_nhds.congr'
  filter_upwards [hres M] with k hk
  apply Fin.ext
  exact hk.symm

theorem coherentGrid_factorial_add (j:ℕ) :
    Tendsto (fun k=>coherentNatR43 (2*Nat.factorial k+j)) atTop
      (𝓝 (coherentNatR43 j)) := by
  apply coherentNatR43_tendsto_of_residue
  intro M
  filter_upwards [eventually_ge_atTop M] with k hk
  change (modulus k+j) % modulus M=j % modulus M
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (modulus_dvd hk),zero_add,Nat.mod_mod]

theorem coherentGrid_factorial_last :
    Tendsto (fun k=>coherentNatR43 (2*Nat.factorial k-1)) atTop (𝓝 coherentGridLast) := by
  apply coherentNatR43_tendsto_of_residue
  intro M
  filter_upwards [eventually_ge_atTop M] with k hk
  exact modulus_last_mod hk

end QuarticProfiniteTransfer

#print axioms QuarticProfiniteTransfer.modulus_last_mod
#print axioms QuarticProfiniteTransfer.coherentNatR43_tendsto_of_residue
#print axioms QuarticProfiniteTransfer.coherentGrid_factorial_add
#print axioms QuarticProfiniteTransfer.coherentGrid_factorial_last
