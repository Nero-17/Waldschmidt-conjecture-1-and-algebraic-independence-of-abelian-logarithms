import Q484.Unnumbered20.ScaledRound
namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Q484.Criterion
open scoped Classical

/-- Restrict one polynomial decomposition to a single system. -/
def restrictRoundSystem {J : Type} {Z : J → ℝ} {z base overhead : ℝ}
    (M : ModelData J Z z base overhead) (a : M.A) :
    ModelData J Z (M.P a (fun j => (Z j : ℂ))) base overhead where
  L := M.L
  A := Unit
  nonemptyA := inferInstance
  finiteL := M.finiteL
  p := M.p
  e := M.e
  hp := M.hp
  P := fun _ => M.P a
  D := M.D
  hD := M.hD
  main := fun _ => M.main a
  power := fun _ => M.power a
  c := M.c
  decomp := M.decomp
  sumBound := fun _ => M.sumBound a
  value := by simp

theorem common_round_models {S : Type} [Fintype S] (p : S → ℝ × ℝ)
    (D : S → Type) [∀ i, Fintype (D i)] (Z : (∀ i, D i) → ℝ)
    (targets : Set ImageTarget) {z base overhead : ℝ}
    (M : ModelData (∀ i, D i) Z z base overhead)
    (cover : ∀ f, targetImages targets f → ∃ a : M.A,
      f.cost S p D (fun i => (Z i : ℂ)) = M.P a (fun i => (Z i : ℂ))) :
    ∀ f, targetImages targets f →
      Nonempty (ModelData (∀ i, D i) Z (f.cost S p D (fun i => (Z i : ℂ))) base overhead) := by
  intro f hf
  obtain ⟨a,ha⟩ := cover f hf
  rw [ha]
  exact ⟨restrictRoundSystem M a⟩

#print axioms common_round_models
end Q484.Unnumbered20
