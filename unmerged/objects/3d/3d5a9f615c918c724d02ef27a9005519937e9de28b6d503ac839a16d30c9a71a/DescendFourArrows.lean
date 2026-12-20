import Q484.HeightFull.DescendOverTail
import Q484.HeightFull.DescendStageEqual
import Q484.HeightFull.GoodOpenTorus
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

theorem descendFourArrows {K : Type} [Field K] [NumberField K] (i : actionRankIndex K)
    (X : Over (Spec (.of (actionRankRing i)))) [QuasiCompact X.hom] [LocallyOfFiniteType X.hom]
    {G : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G]
    (iso : G ≅ (Over.pullback (descendTailBase i)).obj X)
    {J : Type} (c : schemeTorus K J ⟶ G) :
    letI : Algebra (actionRankRing i) K := (actionRankIn i).toAlgebra
    let F := Over.pullback (descendTailBase i)
    letI := GrpObj.ofIso iso
    IsCommMonObj (F.obj X) ∧ IsMonHom iso.hom ∧
    ∀ᶠ j in atTop,
      descendOverAt i (X := 𝟙_ (Over (Spec (.of (actionRankRing i))))) (Y := X) ((Functor.Monoidal.εIso F).inv ≫ η[F.obj X]) j ∧
      descendOverAt i (X := X) (Y := X) ι[F.obj X] j ∧
      descendOverAt i (X := X ⊗ X) (Y := X) ((Functor.Monoidal.μIso F X X).inv ≫ μ[F.obj X]) j ∧
      descendOverAt i (X := schemeTorus (actionRankRing i) J) (Y := X) ((torusBaseChangeIso (actionRankRing i) K J).inv ≫ c ≫ iso.hom) j := by
  letI : Algebra (actionRankRing i) K := (actionRankIn i).toAlgebra
  obtain ⟨noeth,_,_⟩ := actionRankBaseRing (actionRankDen i) (actionRankDen_ne i)
    (actionRankRing i) (actionRankIn_base i)
  let F := Over.pullback (descendTailBase i)
  letI := GrpObj.ofIso iso
  have ht := goodOpenTransport iso
  have hfp : LocallyOfFinitePresentation X.hom :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have hc := QuasiCompact.compactSpace_of_compactSpace X.hom
  have hn := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have h₂ : QuasiCompact (X ⊗ X).hom := by
    change QuasiCompact (pullback.fst X.hom X.hom ≫ X.hom)
    infer_instance
  have hf : LocallyOfFiniteType (X ⊗ X).hom := by
    change LocallyOfFiniteType (pullback.fst X.hom X.hom ≫ X.hom)
    infer_instance
  have hc₂ := QuasiCompact.compactSpace_of_compactSpace (X ⊗ X).hom
  have hn₂ := LocallyOfFiniteType.isLocallyNoetherian (X ⊗ X).hom
  have hc₀ : CompactSpace (𝟙_ (Over (Spec (.of (actionRankRing i))))).left := by
    change CompactSpace (Spec (.of (actionRankRing i)))
    infer_instance
  have hs₀ : QuasiSeparatedSpace (𝟙_ (Over (Spec (.of (actionRankRing i))))).left := by
    change QuasiSeparatedSpace (Spec (.of (actionRankRing i)))
    infer_instance
  have hct : CompactSpace (schemeTorus (actionRankRing i) J).left := by
    change CompactSpace (Spec (.of (torusRing (actionRankRing i) J)))
    infer_instance
  have hst : QuasiSeparatedSpace (schemeTorus (actionRankRing i) J).left := by
    change QuasiSeparatedSpace (Spec (.of (torusRing (actionRankRing i) J)))
    infer_instance
  exact ⟨ht.1,ht.2,(descendOverTail i (X := 𝟙_ (Over (Spec (.of (actionRankRing i))))) (Y := X) ((Functor.Monoidal.εIso F).inv ≫ η[F.obj X])).and
    ((descendOverTail i (X := X) (Y := X) ι[F.obj X]).and
      ((descendOverTail i (X := X ⊗ X) (Y := X) ((Functor.Monoidal.μIso F X X).inv ≫ μ[F.obj X])).and
        (descendOverTail i (X := schemeTorus (actionRankRing i) J) (Y := X) ((torusBaseChangeIso (actionRankRing i) K J).inv ≫ c ≫ iso.hom))))⟩

#print axioms descendFourArrows
end Q484.HeightFull

