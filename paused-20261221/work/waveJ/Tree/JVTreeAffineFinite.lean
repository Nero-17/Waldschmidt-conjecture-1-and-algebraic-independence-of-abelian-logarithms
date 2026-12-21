import Mathlib

open AlgebraicGeometry CategoryTheory

namespace Q484.Curve

universe u
variable {k : Type u} [Field k] {X : Scheme.{u}}

theorem treeAffineGlobalFinite (f : X ⟶ Spec (.of k)) [hf : IsFinite f] :
    (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom).Finite := by
  have htop : f.appTop.hom.Finite := by
    have hU : IsAffineOpen (⊤ : (Spec (.of k)).Opens) := isAffineOpen_top _
    cases hf
    first
    | solve_by_elim
    | rename_i h
      exact (h ⊤ hU).2
  exact htop.comp (RingHom.Finite.of_surjective _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2)

theorem treeAffineGlobalModuleFinite (f : X ⟶ Spec (.of k)) [IsFinite f] :
    letI := (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom).toAlgebra
    Module.Finite k Γ(X, ⊤) :=
  treeAffineGlobalFinite f

end Q484.Curve
