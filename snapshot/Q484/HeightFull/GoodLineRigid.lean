import Q484.HeightFull.GoodLineCompare
import Q484.HeightFull.BaseChangeKernel
import Q484.HeightFull.LineKernel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {S U : Scheme.{0}} {X Y Z T : Over S} {D G B : Over U} {I J : Type}

theorem goodLineRigid (u : U ⟶ S) [GrpObj Z] [GrpObj Y] [GrpObj B]
    (π : X ⟶ Z) (pr : I → (Z ⟶ Y)) [∀ i, IsMonHom (pr i)]
    (fan : IsLimit (Fan.mk (f := fun _ : I => Y) Z pr))
    (L : J → Over Z.left) (lp : ∀ j, Over.mk π.left ⟶ L j)
    (lf : IsLimit (Fan.mk (f := L) (Over.mk π.left) lp))
    (c : D ⟶ G) (a : I → (G ⟶ B)) (e : G ⟶ (Over.pullback u).obj X)
    (d : B ⟶ (Over.pullback u).obj Y) [IsMonHom d]
    (k : T ⟶ X) (m : D ⟶ (Over.pullback u).obj T)
    (hk : k ≫ π = lineBase T ≫ 1)
    (hc : ∀ i, c ≫ a i = 1)
    (hp : ∀ i, a i ≫ d = e ≫ (Over.pullback u).map (π ≫ pr i))
    (h : ∀ j, c ≫ e ≫ (Over.pullback u).map (lineComponent π (lp j)) =
      m ≫ (Over.pullback u).map (k ≫ lineComponent π (lp j))) :
    c ≫ e = m ≫ (Over.pullback u).map k := by
  apply goodLinePullback_ext u π L lp lf
  · apply (baseChangeFan u pr fan).hom_ext
    rintro ⟨i⟩
    change ((c ≫ e) ≫ (Over.pullback u).map π) ≫ (Over.pullback u).map (pr i) =
      ((m ≫ (Over.pullback u).map k) ≫ (Over.pullback u).map π) ≫ (Over.pullback u).map (pr i)
    rw [Category.assoc, ← (Over.pullback u).map_comp, Category.assoc, ← hp, ← Category.assoc,
      hc, MonObj.one_comp, Category.assoc m, ← (Over.pullback u).map_comp, hk,
      Category.assoc, ← (Over.pullback u).map_comp, Category.assoc, MonObj.one_comp,
      MonObj.comp_one, Functor.map_one, MonObj.comp_one]
  · intro j
    rw [Category.assoc, Category.assoc, ← (Over.pullback u).map_comp]
    exact h j

end Q484.Height
