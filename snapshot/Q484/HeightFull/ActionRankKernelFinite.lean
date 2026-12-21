import Q484.HeightFull.ActionRankTorus
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem actionRankKernelFinite {K J : Type} [Field K] [Finite J]
    {G B : Over (Spec (.of K))} [GrpObj B]
    {c : schemeTorus K J ⟶ G} {arrow : G ⟶ B}
    (ker : IsPullback c (lineBase _) arrow 1) :
    let p := pullback.snd arrow.left (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ B).left
    QuasiCompact p ∧ LocallyOfFinitePresentation p ∧ QuasiSeparated p := by
  let u := pullback.lift c.left (lineBase (schemeTorus K J)).left (ker.map (Over.forget _)).w
  have hu : IsIso u := (actionRankTorusIso ker).2
  let p := pullback.snd arrow.left (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ B).left
  have h : u ≫ p = (schemeTorus K J).hom := pullback.lift_snd _ _ _
  change QuasiCompact p ∧ LocallyOfFinitePresentation p ∧ QuasiSeparated p
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @QuasiCompact) u,
    ← MorphismProperty.cancel_left_of_respectsIso (P := @LocallyOfFinitePresentation) u,
    ← MorphismProperty.cancel_left_of_respectsIso (P := @QuasiSeparated) u, h]
  exact actionRankTorus K J

#print axioms actionRankKernelFinite
end Q484.HeightFull
