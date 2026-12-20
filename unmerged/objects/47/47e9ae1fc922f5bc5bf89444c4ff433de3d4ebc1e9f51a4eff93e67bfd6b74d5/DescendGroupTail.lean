import Q484.HeightFull.DescendNextGroup
import Q484.HeightFull.DescendSquare
import Q484.HeightFull.DescendFourArrows
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 120000

theorem descendGroupSquares {K : Type} [Field K] [NumberField K] (j : actionRankIndex K)
    {W : Scheme.{0}} (X : Over W) [Flat X.hom] [IsSeparated X.hom]
    (u : Spec (.of (actionRankRing j)) ⟶ W) (a : Spec (.of K) ⟶ W)
    (h : descendTailBase j ≫ u = a)
    {G : Over (Spec (.of K))} [GrpObj G]
    [GrpObj ((Over.pullback a).obj X)] [IsCommMonObj ((Over.pullback a).obj X)]
    (iso : G ≅ (Over.pullback a).obj X) [IsMonHom iso.hom] :
    let F := Over.pullback a
    descendSquare (X := 𝟙_ (Over W)) (Y := X) h ((Functor.Monoidal.εIso F).inv ≫ η[F.obj X]) →
    descendSquare (X := X) (Y := X) h ι[F.obj X] →
    descendSquare (X := X ⊗ X) (Y := X) h ((Functor.Monoidal.μIso F X X).inv ≫ μ[F.obj X]) →
    ∃ (_ : GrpObj ((Over.pullback u).obj X)) (_ : IsCommMonObj ((Over.pullback u).obj X)),
      IsMonHom (iso ≪≫ (goodOpenIso X u _ a h).symm).hom := by
  intro F
  rintro ⟨s,hs⟩ ⟨r,hr⟩ ⟨m,hmu⟩
  obtain ⟨g,z,hz⟩ := descendNextGroup j X u a h s r m hs hr hmu
  refine ⟨g,z,?_⟩
  rw [Iso.trans_hom,Iso.symm_hom]
  infer_instance

theorem descendGroupTail {K : Type} [Field K] [NumberField K] (i : actionRankIndex K)
    (X : Over (Spec (.of (actionRankRing i)))) [QuasiCompact X.hom] [LocallyOfFiniteType X.hom]
    [Flat X.hom] [IsSeparated X.hom]
    {G : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G]
    (iso : G ≅ (Over.pullback (descendTailBase i)).obj X)
    {J : Type} (c : schemeTorus K J ⟶ G) :
    letI : Algebra (actionRankRing i) K := (actionRankIn i).toAlgebra
    ∀ᶠ j in atTop,
      let Z := (Over.pullback (descendNext i j)).obj X
      (∃ (_ : GrpObj Z) (_ : IsCommMonObj Z),
        IsMonHom (iso ≪≫ (goodOpenIso X _ _ _ (descendNextComm i j)).symm).hom) ∧
      descendOverAt i (X := schemeTorus (actionRankRing i) J) (Y := X)
        ((torusBaseChangeIso (actionRankRing i) K J).inv ≫ c ≫ iso.hom) j := by
  letI : Algebra (actionRankRing i) K := (actionRankIn i).toAlgebra
  letI := GrpObj.ofIso iso
  obtain ⟨hc,hm,ht⟩ := descendFourArrows i X iso c
  refine ht.mono ?_
  intro j hj
  exact ⟨descendGroupSquares (i ⊔ j) (W := Spec (.of (actionRankRing i)))
    X (descendNext i j) (descendTailBase i) (descendNextComm i j) (G := G) iso
    (descendToSquare i j (X := 𝟙_ (Over (Spec (.of (actionRankRing i))))) (Y := X) _ hj.1)
    (descendToSquare i j (X := X) (Y := X) _ hj.2.1)
    (descendToSquare i j (X := X ⊗ X) (Y := X) _ hj.2.2.1), hj.2.2.2⟩

#print axioms descendGroupTail
end Q484.HeightFull

