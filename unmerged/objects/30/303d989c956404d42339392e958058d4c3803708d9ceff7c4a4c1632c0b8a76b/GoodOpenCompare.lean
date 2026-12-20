import Q484.HeightFull.GoodOpenPresentation
import Q484.HeightFull.GoodOpenAdd
import Q484.HeightFull.GenericProjection

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits NumberField
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Geometry Q484.Readout Q484.Division IntegralTorus
set_option maxHeartbeats 8000000
set_option maxRecDepth 7000
set_option backward.isDefEq.respectTransparency false

variable {R O I J K Ω : Type} [CommRing R] [CommRing O] [IsDomain O]
  [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [Finite J]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]

theorem LocalPresentation.from_good_open_compare
    (N : ℕ) (P : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (toricMap : (J → Additive Ωˣ) →+ fieldRows G Ω)
    (p : fieldRows G Ω →+ (I → fieldRows B Ω))
    (H : IntermediateField K Ω) [Algebra O H] [IsFractionRing O H]
    (b : R →+* O) (hN : IsUnit (N : O))
    {X Y Z : Over (Spec (.of R))} [GrpObj X] [IsCommMonObj X]
    [GrpObj Y] [IsCommMonObj Y] [GrpObj Z] [IsCommMonObj Z] [IsSeparated Y.hom] [IsSeparated X.hom]
    (π : X ⟶ Z) [IsMonHom π] (pr : I → (Z ⟶ Y)) [∀ s, IsMonHom (pr s)]
    (fan : IsLimit (Fan.mk (f := fun _ : I => Y) Z pr))
    (E L : J → Over Z.left) (zero : ∀ j, Z.left ⟶ (E j).left)
    (hz : ∀ j, zero j ≫ (E j).hom = 𝟙 Z.left)
    (i : ∀ j, L j ⟶ E j) [∀ j, IsOpenImmersion (i j).left]
    (complement : ∀ j, Set.range (i j).left = (Set.range (zero j))ᶜ)
    (lp : ∀ j, Over.mk π.left ⟶ L j)
    (lf : IsLimit (Fan.mk (f := L) (Over.mk π.left) lp))
    (charts : ∀ j, ∀ y : Z.left, ∃ U : Z.left.Opens, y ∈ U ∧ LineChart (E j) (zero j) U)
    (incl : schemeTorus R J ⟶ X) (t : schemeTorus R J ⟶ Over.mk (𝟙 (Spec (.of R))))
    (sq : IsPullback incl t π 1)
    [IsFinite (modelMultiply Y N).left]
    [Etale (modelMultiply ((Over.pullback (invertMultiply R N)).obj Y) N).left] :
    let F := Over.pullback (Spec.map (CommRingCat.ofHom b))
    letI := b.toAlgebra
    let tH := Spec.map (CommRingCat.ofHom (algebraMap O H))
    let inc := torusLift R O J ≫ F.map incl
    ∀ (c : schemeTorus K J ⟶ G) (a : I → (G ⟶ B)),
      (∀ z, (toricMap z).toMul = unitPoint K Ω J z ≫ c) →
      (∀ x s, (p x s).toMul = x.toMul ≫ a s) →
      ∀ (e : (Over.pullback (fieldSpecMap K H)).obj G ≅ (Over.pullback tH).obj (F.obj X))
        [IsMonHom e.hom]
        (d : (Over.pullback (fieldSpecMap K H)).obj B ≅ (Over.pullback tH).obj (F.obj Y))
        [IsMonHom d.hom],
      (∀ s, (Over.pullback (fieldSpecMap K H)).map (a s) ≫ d.hom =
        e.hom ≫ (Over.pullback tH).map (F.map π ≫ F.map (pr s))) →
      (torusLift K H J ≫ (Over.pullback (fieldSpecMap K H)).map c ≫ e.hom =
        torusLift O H J ≫ (Over.pullback tH).map inc) →
      ∀ r : integralPoints (F.obj X),
      restrictPoints G (fieldPointArrow K Ω) P =
        towerPoints K H Ω G (modelGenericMap G (F.obj X) e r) →
      LocalPresentation G B N P toricMap p H O := by
  intro F tH inc c a hi hp e _ d _ square ct r integral
  letI := b.toAlgebra
  have : IsSeparated (F.obj X).hom := by
    change IsSeparated (pullback.snd X.hom (Spec.map (CommRingCat.ofHom b)))
    infer_instance
  obtain ⟨torusO, tor⟩ := goodOpenTorusAdd e c inc ct toricMap hi
  exact LocalPresentation.from_good_open_kernel G B N P toricMap p H b hN π pr fan E L zero hz
    i complement lp lf charts incl t sq torusO tor (modelGenericMap G (F.obj X) e)
    (modelGenericMap B (F.obj Y) d)
    (modelGenericMap_projection e d (F.map π) (fun s => F.map (pr s)) a p hp square)
    (modelGenericMap_toric e c inc ct toricMap hi torusO tor) r integral
    (geometricCompare B (F.obj Y) d Ω) (modelGenericMap_extension B (F.obj Y) d Ω)

end Q484.Height
