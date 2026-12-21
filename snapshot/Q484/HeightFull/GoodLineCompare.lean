import Q484.HeightFull.LineProduct
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.Height
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {S U : Scheme.{0}} {X Z : Over S} {D : Over U} {J : Type}

theorem goodLinePullback_ext (u : U ⟶ S) (π : X ⟶ Z) (L : J → Over Z.left)
    (lp : ∀ j, Over.mk π.left ⟶ L j)
    (lf : IsLimit (Fan.mk (f := L) (Over.mk π.left) lp))
    {x y : D ⟶ (Over.pullback u).obj X}
    (hb : x ≫ (Over.pullback u).map π = y ≫ (Over.pullback u).map π)
    (h : ∀ j, x ≫ (Over.pullback u).map (lineComponent π (lp j)) =
      y ≫ (Over.pullback u).map (lineComponent π (lp j))) : x = y := by
  apply ((Over.mapPullbackAdj u).homEquiv D X).symm.injective
  apply lineProduct_ext π L lp lf
  · rw [← (Over.mapPullbackAdj u).homEquiv_naturality_right_symm,
      ← (Over.mapPullbackAdj u).homEquiv_naturality_right_symm, hb]
  · intro j
    rw [← (Over.mapPullbackAdj u).homEquiv_naturality_right_symm,
      ← (Over.mapPullbackAdj u).homEquiv_naturality_right_symm, h j]

theorem goodLinePullback_components [Nonempty J] (u : U ⟶ S) (π : X ⟶ Z) (L : J → Over Z.left)
    (lp : ∀ j, Over.mk π.left ⟶ L j)
    (lf : IsLimit (Fan.mk (f := L) (Over.mk π.left) lp))
    {x y : D ⟶ (Over.pullback u).obj X}
    (h : ∀ j, x ≫ (Over.pullback u).map (lineComponent π (lp j)) =
      y ≫ (Over.pullback u).map (lineComponent π (lp j))) : x = y := by
  refine goodLinePullback_ext u π L lp lf ?_ h
  obtain ⟨j⟩ := ‹Nonempty J›
  have he := congrArg (fun a => a ≫ (Over.pullback u).map (lineProjection Z (L j))) (h j)
  simpa only [Category.assoc, ← (Over.pullback u).map_comp, lineComponent_projection] using he

end Q484.Height
