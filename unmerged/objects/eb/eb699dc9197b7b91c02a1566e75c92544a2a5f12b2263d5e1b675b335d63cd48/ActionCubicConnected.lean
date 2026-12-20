import Q484.HeightFull.VectorCubicClosed
import Mathlib

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {K : Type} [Field K] (a b : K)

theorem actionCubicConnected [GeometricallyIrreducible (vectorCubic a b).hom] :
    GeometricallyConnected (vectorCubic a b).hom := by
  constructor
  intro F _ y Z fst snd sq
  haveI : IrreducibleSpace Z :=
    GeometricallyIrreducible.geometrically_irreducibleSpace y fst snd sq
  infer_instance

theorem actionCubicConnectedOfAlgClosed
    (h : ∀ (F : Type) [Field F] [Algebra K F] [IsAlgClosed F],
      ConnectedSpace ↥(pullback (vectorCubic a b).hom (fieldSpecMap K F) : Scheme)) :
    GeometricallyConnected (vectorCubic a b).hom := by
  constructor
  intro F _ y Z fst snd sq
  let g := fieldSpecMap F (AlgebraicClosure F)
  letI : Algebra K (AlgebraicClosure F) := (Spec.preimage (g ≫ y)).hom.toAlgebra
  have hg : g ≫ y = fieldSpecMap K (AlgebraicClosure F) := (Spec.map_preimage _).symm
  haveI : Surjective g := by
    constructor
    intro x
    exact ⟨(⊥ : PrimeSpectrum (AlgebraicClosure F)),Subsingleton.elim _ _⟩
  have conn : ConnectedSpace ↥(pullback (vectorCubic a b).hom (g ≫ y) : Scheme) := by
    rw [hg]
    exact h (AlgebraicClosure F)
  let e := pullbackLeftPullbackSndIso (vectorCubic a b).hom y g
  haveI := e.inv.surjective.connectedSpace e.inv.continuous
  haveI := (pullback.fst (pullback.snd (vectorCubic a b).hom y) g).surjective.connectedSpace
    (pullback.fst (pullback.snd (vectorCubic a b).hom y) g).continuous
  exact sq.isoPullback.inv.surjective.connectedSpace sq.isoPullback.inv.continuous

#print axioms actionCubicConnected
#print axioms actionCubicConnectedOfAlgClosed


variable {a b}
theorem actionCubicConnectedIso {X : Over (Spec (.of K))}
    [GeometricallyConnected X.hom] (e : X ≅ vectorCubic a b) :
    GeometricallyConnected (vectorCubic a b).hom := by
  rw [← Over.w e.inv]
  exact (MorphismProperty.cancel_left_of_respectsIso @GeometricallyConnected
    e.inv.left X.hom).mpr inferInstance

#print axioms actionCubicConnectedIso
end Q484.HeightFull
