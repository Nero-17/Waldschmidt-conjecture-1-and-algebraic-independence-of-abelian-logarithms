import Mathlib

namespace Q484.PackSeven
open scoped InnerProductSpace

variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D A : I → E →ₗ[ℝ] E)
    (adj : ∀ i (u v : E), ⟪D i u, v⟫_ℝ = ⟪u, A i v⟫_ℝ)
    (B : Submodule ℝ E) (closed : ∀ i, ∀ b ∈ B, D i b = 0)

include adj closed in
theorem n6CreationVacuum (u : E)
    (hu : u ∈ B ⊔ ⨆ i, LinearMap.range (A i)) (du : ∀ i, D i u = 0) :
    u ∈ B := by
  obtain ⟨b,hb,v,hv,eq⟩ := Submodule.mem_sup.mp hu
  have dv (i : I) : D i v = 0 := by
    have h := du i
    rwa [← eq,map_add,closed i b hb,zero_add] at h
  have orth : (⨆ i, LinearMap.range (A i)) ≤ (Submodule.span ℝ {v})ᗮ := by
    apply iSup_le
    intro i y hy
    obtain ⟨x,rfl⟩ := hy
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [← adj i v x,dv i,inner_zero_left]
  have zero : v = 0 :=
    inner_self_eq_zero.mp (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (orth hv))
  rwa [← eq,zero,add_zero]

/- N6Kodaira, TeX 854. At closedSec of n6BlockHarmonicJet identify B
with the actual represented section space and use the creation layers V.
Supply the geometric adjoint identity and annihilation on B. Finiteness,
stability from the commutators, density and the section representatives
are still required at the block application. -/
include adj closed in
theorem n6CreationVacuumLayers (V : ℕ → Submodule ℝ E)
    (base : V 0 = B)
    (step : ∀ n, V (n+1) = V n ⊔ ⨆ i, (V n).map (A i)) :
    ∀ n, ∀ u ∈ V n, (∀ i, D i u = 0) → u ∈ B := by
  have layers (n : ℕ) : V n ≤ B ⊔ ⨆ i, LinearMap.range (A i) := by
    induction n with
    | zero => rw [base]; exact le_sup_left
    | succ n ih =>
      rw [step]
      refine sup_le ih (le_trans ?_ le_sup_right)
      apply iSup_mono
      intro i y hy
      obtain ⟨x,_,he⟩ := hy
      exact ⟨x,he⟩
  intro n u hu du
  exact n6CreationVacuum D A adj B closed u (layers n hu) du

#print axioms n6CreationVacuum
#print axioms n6CreationVacuumLayers
end Q484.PackSeven
