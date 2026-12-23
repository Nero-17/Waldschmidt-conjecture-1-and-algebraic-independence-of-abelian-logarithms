import Mathlib

namespace Q484.Curve

theorem n49JointEntrySelection {F L J S : Type*} [Field F] [Field L] [Algebra F L]
    (w a : J → ℕ) (x : S → L) (indep : AlgebraicIndependent F x)
    (select : (Σ j, Fin (w j) × Fin (a j)) ↪ S) :
    ∃ M : ∀ j, Matrix (Fin (w j)) (Fin (a j)) L,
      (∀ j r c, M j r c = x (select ⟨j,r,c⟩)) ∧
      AlgebraicIndependent F (fun u : Σ j, Fin (w j) × Fin (a j) =>
        M u.1 u.2.1 u.2.2) ∧
      ∀ j, AlgebraicIndependent F (fun u : Fin (w j) × Fin (a j) => M j u.1 u.2) := by
  let M : ∀ j, Matrix (Fin (w j)) (Fin (a j)) L :=
    fun j => Matrix.of fun r c => x (select ⟨j,r,c⟩)
  have joint := indep.comp select select.injective
  refine ⟨M, fun _ _ _ => rfl, joint, ?_⟩
  intro j
  exact joint.comp (fun u : Fin (w j) × Fin (a j) =>
    (⟨j,u⟩ : Σ k, Fin (w k) × Fin (a k))) (@sigma_mk_injective J (fun k => Fin (w k) × Fin (a k)) j)

#print axioms n49JointEntrySelection
end Q484.Curve
