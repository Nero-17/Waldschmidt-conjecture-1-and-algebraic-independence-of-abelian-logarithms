import Q484.HeightFull.GoodOpenGroup
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj MonoidalCategory
namespace Q484.HeightFull
open Q484.Height
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000

theorem descendKernelMon {S T B : Scheme.{0}} {b : B ⟶ S} {t : T ⟶ S} {k : B ⟶ T}
    (h : k ≫ t = b) (X : Over S) [GrpObj X] :
    IsMonHom (goodOpenIso X t k b h).inv := by
  subst b
  have he : (goodOpenIso X t k (k ≫ t) rfl).inv =
      (Over.pullbackComp k t).hom.app X := by simp [goodOpenIso]
  rw [he]
  let F := Over.pullback (k ≫ t)
  let G := Over.pullback t
  let H := Over.pullback k
  let τ := (Over.pullbackComp k t).hom
  constructor
  · change (Functor.LaxMonoidal.ε F ≫ F.map η[X]) ≫ τ.app X =
      Functor.LaxMonoidal.ε H ≫ H.map (Functor.LaxMonoidal.ε G ≫ G.map η[X])
    rw [Category.assoc, τ.naturality, ← Category.assoc, NatTrans.IsMonoidal.unit,
      Functor.LaxMonoidal.comp_ε, Category.assoc, H.map_comp]
    rfl
  · change (Functor.LaxMonoidal.μ F X X ≫ F.map μ[X]) ≫ τ.app X =
      (τ.app X ⊗ₘ τ.app X) ≫ Functor.LaxMonoidal.μ H (G.obj X) (G.obj X) ≫
        H.map (Functor.LaxMonoidal.μ G X X ≫ G.map μ[X])
    rw [Category.assoc, τ.naturality, ← Category.assoc, NatTrans.IsMonoidal.tensor,
      Functor.LaxMonoidal.comp_μ, Category.assoc, Category.assoc, H.map_comp]
    rfl

#print axioms descendKernelMon
end Q484.HeightFull
