import Q484.HeightFull.GoodOpenFixedComm
import Q484.HeightFull.GoodOpenSpecCompare
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Geometry Q484.Readout IntegralTorus
set_option maxHeartbeats 1400000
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
      let _ := b.toAlgebra
  have h : ∀ r : R, algebraMap K H (algebraMap R K r) = algebraMap O H (algebraMap R O r) :=
    goodOpenFixed_comm s hu b hb
  exact goodOpenSpecCompare (R := R) (K := K) (O := O) (H := H) h π pr incl c a e₀ d₀ hp hc

end Q484.Height
