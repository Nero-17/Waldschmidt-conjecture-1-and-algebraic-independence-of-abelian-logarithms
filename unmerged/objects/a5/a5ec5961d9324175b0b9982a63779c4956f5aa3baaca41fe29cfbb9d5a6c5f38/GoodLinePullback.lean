import Q484.HeightFull.GoodLineFixed
import Q484.HeightFull.GoodLineProjection
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open IntegralTorus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {R K I J : Type} [CommRing R] [CommRing K] [Algebra R K] [Finite J]
    {X Y Z : Over (Spec (.of R))} {G B : Over (Spec (.of K))}
local notation "F" => (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K))))

theorem goodLinePullback [GrpObj Z] [GrpObj Y] [GrpObj B]
    (π : X ⟶ Z) (pr : I → (Z ⟶ Y)) [∀ i, IsMonHom (pr i)]
    (fan : IsLimit (Fan.mk (f := fun _ : I => Y) Z pr))
    (L : J → Over Z.left) (v : Over.mk π.left ≅ ∏ᶜ L)
    (rigid : ∀ j, schemeTorus R Unit ≅ pullback (lineProjection Z (L j)) (1 : Over.mk (𝟙 _) ⟶ Z))
    (c : schemeTorus K J ⟶ G) (a : I → (G ⟶ B)) (e : G ⟶ (F).obj X)
    (d : B ⟶ (F).obj Y) [IsMonHom d]
    (hc : ∀ i, c ≫ a i = 1)
    (hp : ∀ i, a i ≫ d = e ≫ (F).map (π ≫ pr i))
    {N : J → Over (Spec (.of K))} (f : ∀ j, N j ⟶ B)
    (p : J → ((F).obj Z ⟶ B)) (q : ∀ j, (F).obj (lineFactor Z (L j)) ⟶ N j)
    (sq : ∀ j, IsPullback ((F).map (lineProjection Z (L j))) (q j) (p j) (f j))
    (r : ∀ j, G ⟶ N j) (b : ∀ j, schemeTorus K Unit ⟶ N j)
    (hr : ∀ j, c ≫ r j = torusProjection K J j ≫ b j)
    (he : ∀ j, e ≫ (F).map (lineComponent π (v.hom ≫ Pi.π L j)) ≫ q j = r j)
    (hb : ∀ j, torusLift R K Unit ≫ (F).map (goodLineAxis (rigid j)) ≫ q j = b j) :
    ∃ k : schemeTorus R J ⟶ X, IsPullback k (lineBase _) π 1 ∧
      c ≫ e = torusLift R K J ≫ (F).map k := by
  obtain ⟨k, hk, hs⟩ := goodLineKernel π L v rigid
  have hz : (c ≫ e) ≫ (F).map π = (torusLift R K J ≫ (F).map k) ≫ (F).map π := by
    apply (baseChangeFan (Spec.map (CommRingCat.ofHom (algebraMap R K))) pr fan).hom_ext
    rintro ⟨i⟩
    change ((c ≫ e) ≫ (F).map π) ≫ (F).map (pr i) =
      ((torusLift R K J ≫ (F).map k) ≫ (F).map π) ≫ (F).map (pr i)
    rw [Category.assoc, ← Functor.map_comp, Category.assoc, ← hp, ← Category.assoc,
      hc, MonObj.one_comp, Category.assoc (torusLift R K J), ← Functor.map_comp, hk.w,
      Category.assoc, ← Functor.map_comp, Category.assoc, MonObj.one_comp,
      MonObj.comp_one, Functor.map_one, MonObj.comp_one]
  refine ⟨k, hk, goodLinePullback_ext _ π L _ (goodLineFanIso v) hz ?_⟩
  intro j
  apply (sq j).hom_ext
  · rw [Category.assoc (c ≫ e), Category.assoc (torusLift R K J ≫ (F).map k),
      ← Functor.map_comp, lineComponent_projection]
    exact hz
  · rw [Category.assoc (c ≫ e), Category.assoc c, he, hr,
      Category.assoc (torusLift R K J), ← Functor.map_comp, hs, Functor.map_comp,
      ← Category.assoc (torusLift R K J), torusLift_projection, Category.assoc,
      Category.assoc, Category.assoc, hb]

end Q484.Height

