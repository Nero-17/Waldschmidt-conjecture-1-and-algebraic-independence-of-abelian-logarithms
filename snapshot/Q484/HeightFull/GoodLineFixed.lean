import Q484.HeightFull.GoodLineKernel
import Q484.HeightFull.GoodLineRigid
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open IntegralTorus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {O I J : Type} [CommRing O] [Finite J] {U : Scheme.{0}}
    {X Y Z : Over (Spec (.of O))} {D G B : Over U}

theorem goodLineFixed (u : U ⟶ Spec (.of O)) [GrpObj Z] [GrpObj Y] [GrpObj B]
    (π : X ⟶ Z) (pr : I → (Z ⟶ Y)) [∀ i, IsMonHom (pr i)]
    (fan : IsLimit (Fan.mk (f := fun _ : I => Y) Z pr))
    (L : J → Over Z.left) (v : Over.mk π.left ≅ ∏ᶜ L)
    (rigid : ∀ j, schemeTorus O Unit ≅ pullback (lineProjection Z (L j)) (1 : Over.mk (𝟙 _) ⟶ Z))
    (c : D ⟶ G) (a : I → (G ⟶ B)) (e : G ⟶ (Over.pullback u).obj X)
    (d : B ⟶ (Over.pullback u).obj Y) [IsMonHom d]
    (m : D ⟶ (Over.pullback u).obj (schemeTorus O J))
    (hc : ∀ i, c ≫ a i = 1)
    (hp : ∀ i, a i ≫ d = e ≫ (Over.pullback u).map (π ≫ pr i))
    (h : ∀ j, c ≫ e ≫ (Over.pullback u).map (lineComponent π (v.hom ≫ Pi.π L j)) =
      m ≫ (Over.pullback u).map (torusProjection O J j ≫ goodLineAxis (rigid j))) :
    ∃ k : schemeTorus O J ⟶ X, IsPullback k (lineBase _) π 1 ∧
      c ≫ e = m ≫ (Over.pullback u).map k := by
  obtain ⟨k, hk, hs⟩ := goodLineKernel π L v rigid
  refine ⟨k, hk, goodLineRigid u π pr fan L _ (goodLineFanIso v) c a e d k m hk.w hc hp ?_⟩
  intro j
  rw [hs]
  exact h j

end Q484.Height
