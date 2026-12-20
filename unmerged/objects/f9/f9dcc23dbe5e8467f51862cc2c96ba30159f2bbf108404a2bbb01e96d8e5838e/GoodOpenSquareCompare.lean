import Q484.HeightFull.GoodOpenGeneric
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Geometry Q484.Readout IntegralTorus
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

theorem goodOpenSquare_compare {U V T W : Scheme.{0}} {u : U ⟶ W} {k : T ⟶ U}
    {b : V ⟶ W} {t : T ⟶ V} (h : k ≫ u = t ≫ b)
    {G B Dk : Over U} {Do : Over V} {X Y Z A : Over W} {Dh : Over T}
    [GrpObj G] [GrpObj B] [GrpObj X] [GrpObj Y]
    {I : Type} (π : X ⟶ Z) (pr : I → (Z ⟶ Y)) (a : I → (G ⟶ B))
    (e₀ : G ≅ (Over.pullback u).obj X) [IsMonHom e₀.hom]
    (d₀ : B ≅ (Over.pullback u).obj Y) [IsMonHom d₀.hom]
    (c : Dk ⟶ G) (i : A ⟶ X)
    (mk : Dk ⟶ (Over.pullback u).obj A) (mo : Do ⟶ (Over.pullback b).obj A)
    (nk : Dh ⟶ (Over.pullback k).obj Dk) (no : Dh ⟶ (Over.pullback t).obj Do)
    (hp : ∀ j, a j ≫ d₀.hom = e₀.hom ≫ (Over.pullback u).map (π ≫ pr j))
    (hc : c ≫ e₀.hom = mk ≫ (Over.pullback u).map i)
    (hh : nk ≫ (Over.pullback k).map mk ≫ (goodOpenChange u k b t h).hom.app A =
      no ≫ (Over.pullback t).map mo) :
    let F := Over.pullback b
    ∃ (e : (Over.pullback k).obj G ≅ (Over.pullback t).obj (F.obj X))
      (d : (Over.pullback k).obj B ≅ (Over.pullback t).obj (F.obj Y)),
      IsMonHom e.hom ∧ IsMonHom d.hom ∧
      e.hom.left ≫ pullback.fst (F.obj X).hom t ≫ pullback.fst X.hom b =
        pullback.fst G.hom k ≫ e₀.hom.left ≫ pullback.fst X.hom u ∧
      (∀ j, (Over.pullback k).map (a j) ≫ d.hom =
        e.hom ≫ (Over.pullback t).map (F.map π ≫ F.map (pr j))) ∧
      nk ≫ (Over.pullback k).map c ≫ e.hom =
        no ≫ (Over.pullback t).map (mo ≫ F.map i) := by
  refine ⟨goodOpenSquareIso h e₀, goodOpenSquareIso h d₀, goodOpenSquareIso_mon h e₀,
    goodOpenSquareIso_mon h d₀, goodOpenSquareIso_fst h e₀, ?_,
    goodOpenSquareIso_kernel h e₀ c i mk mo nk no hc hh⟩
  intro j
  have hi := goodOpenSquareIso_natural h e₀ d₀ (a j) (π ≫ pr j) (hp j)
  rw [(Over.pullback b).map_comp] at hi
  exact hi

theorem goodOpenFixed_over {K R : Type} [Field K] [NumberField K] [CommRing R]
    [Algebra (𝓞 K) R] [Algebra R K]
    (hu : ∀ x : 𝓞 K, algebraMap R K (algebraMap (𝓞 K) R x) = (x : K))
    {G : Over (Spec (.of K))} {X : Over (Spec (.of R))}
    (e : G ≅ (Over.pullback (goodOpenSpec R K)).obj X) :
    (e.hom.left ≫ pullback.fst X.hom (goodOpenSpec R K)) ≫ X.hom ≫ goodOpenSpec (𝓞 K) R =
      G.hom ≫ goodOpenSpec (𝓞 K) K := by
  have h : goodOpenSpec R K ≫ goodOpenSpec (𝓞 K) R = goodOpenSpec (𝓞 K) K := by
    unfold goodOpenSpec
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext hu))
  rw [Category.assoc, ← Category.assoc (pullback.fst _ _), pullback.condition,
    Category.assoc, h, ← Category.assoc]
  exact congrArg (· ≫ goodOpenSpec (𝓞 K) K) (Over.w e.hom)

end Q484.Height
