import Q484.HeightFull.GoodOpenGeneric
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Geometry Q484.Readout IntegralTorus
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000

theorem goodOpenFixed {K Ω R I J : Type} [Field K] [NumberField K] [CommRing R]
    [Field Ω] [Algebra K Ω] [Algebra (𝓞 K) R] (s : 𝓞 K) [IsLocalization.Away s R]
    [Algebra R K] (hu : ∀ x : 𝓞 K, algebraMap R K (algebraMap (𝓞 K) R x) = (x : K))
    {G B : Over (Spec (.of K))} [GrpObj G] [GrpObj B]
    {X Y Z : Over (Spec (.of R))} [GrpObj X] [GrpObj Y]
    (π : X ⟶ Z) (pr : I → (Z ⟶ Y)) (incl : schemeTorus R J ⟶ X)
    (c : schemeTorus K J ⟶ G) (a : I → (G ⟶ B))
    (e₀ : G ≅ (Over.pullback (goodOpenSpec R K)).obj X) [IsMonHom e₀.hom]
    (d₀ : B ≅ (Over.pullback (goodOpenSpec R K)).obj Y) [IsMonHom d₀.hom]
    (hp : ∀ j, a j ≫ d₀.hom = e₀.hom ≫ (Over.pullback (goodOpenSpec R K)).map (π ≫ pr j))
    (hc : c ≫ e₀.hom = torusLift R K J ≫ (Over.pullback (goodOpenSpec R K)).map incl) :
    let g := e₀.hom.left ≫ pullback.fst X.hom (goodOpenSpec R K)
    ∀ (H : IntermediateField K Ω) (O : Type) [CommRing O] [IsDomain O]
      [Algebra O H] [IsFractionRing O H] (b : R →+* O),
      (∀ x : 𝓞 K, algebraMap O H (b (algebraMap (𝓞 K) R x)) = algebraMap K H x) →
      let f := Spec.map (CommRingCat.ofHom b)
      let F := Over.pullback f
      letI := b.toAlgebra
      let tH := Spec.map (CommRingCat.ofHom (algebraMap O H))
      let inc := torusLift R O J ≫ F.map incl
      ∃ (e : (Over.pullback (fieldSpecMap K H)).obj G ≅ (Over.pullback tH).obj (F.obj X))
        (d : (Over.pullback (fieldSpecMap K H)).obj B ≅ (Over.pullback tH).obj (F.obj Y)),
        IsMonHom e.hom ∧ IsMonHom d.hom ∧
        e.hom.left ≫ pullback.fst (F.obj X).hom tH ≫ pullback.fst X.hom f =
          pullback.fst G.hom (fieldSpecMap K H) ≫ g ∧
        (∀ j, (Over.pullback (fieldSpecMap K H)).map (a j) ≫ d.hom =
          e.hom ≫ (Over.pullback tH).map (F.map π ≫ F.map (pr j))) ∧
        torusLift K H J ≫ (Over.pullback (fieldSpecMap K H)).map c ≫ e.hom =
          torusLift O H J ≫ (Over.pullback tH).map inc := by
  intro g H O _ _ _ _ b hb
  letI := b.toAlgebra
  have h : ∀ r : R, algebraMap K H (algebraMap R K r) = algebraMap O H (algebraMap R O r) := by
    have hh : (algebraMap K H).comp (algebraMap R K) = (algebraMap O H).comp b := by
      apply IsLocalization.ringHom_ext (Submonoid.powers s)
      apply RingHom.ext
      intro x
      simp only [RingHom.comp_apply, hu, hb]
    exact DFunLike.congr_fun hh
  have hw := goodOpenSpec_comm (R := R) (K := K) (O := O) (H := H) h
  have ht := goodOpenTorus_comm (R := R) (K := K) (O := O) (H := H) h J
  have hc' := goodOpenSquareIso_kernel hw e₀ c incl (torusLift R K J) (torusLift R O J)
    (torusLift K H J) (torusLift O H J) hc ht
  refine ⟨goodOpenSquareIso hw e₀, goodOpenSquareIso hw d₀, goodOpenSquareIso_mon hw e₀,
    goodOpenSquareIso_mon hw d₀, goodOpenSquareIso_fst hw e₀, ?_, hc'⟩
  intro j
  have hi := goodOpenSquareIso_natural hw e₀ d₀ (a j) (π ≫ pr j) (hp j)
  rw [(Over.pullback (goodOpenSpec R O)).map_comp] at hi
  exact hi

end Q484.Height

