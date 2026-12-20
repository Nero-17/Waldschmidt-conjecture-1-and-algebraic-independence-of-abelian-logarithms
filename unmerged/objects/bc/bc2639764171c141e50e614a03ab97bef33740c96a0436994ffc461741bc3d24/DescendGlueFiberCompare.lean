import Q484.HeightFull.DescendGlueCompare
import Q484.HeightFull.DescendFiberCompare
open scoped CategoryTheory.MonObj
open Q484.Height Q484.Height.IntegralTorus Q484.Geometry Q484.JointCrystal
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {P S : Scheme.{0}} (p : P ⟶ S) {J : Type} (U : J → S.Opens)

variable (t : ∀ i j, (descendDouble p U i j).toScheme ⟶ (descendDouble p U j i).toScheme)
  (overBase : ∀ i j, t i j ≫ (descendDouble p U j i).ι ≫ p =
    (descendDouble p U i j).ι ≫ p)
  (diagonal : ∀ i, t i i = 𝟙 _)
  (inverse : ∀ i j, t i j ≫ t j i = 𝟙 _)
  (law : ∀ {W : Scheme.{0}} (i j k : J)
    (a : W ⟶ (descendDouble p U i j).toScheme)
    (b : W ⟶ (descendDouble p U i k).toScheme)
    (c : W ⟶ (descendDouble p U j k).toScheme),
    a ≫ (descendDouble p U i j).ι = b ≫ (descendDouble p U i k).ι →
    c ≫ (descendDouble p U j k).ι = a ≫ t i j ≫ (descendDouble p U j i).ι →
    c ≫ t j k ≫ (descendDouble p U k j).ι = b ≫ t i k ≫ (descendDouble p U k i).ι)

theorem descendGlueFiberCompare {R K L : Type} [CommRing R] [Field K] [NumberField K] [Algebra R K]
    {G B W : Over (Spec (.of K))} [GrpObj G] [GrpObj B] {π : G ⟶ B}
    {c : schemeTorus K L ⟶ G} (ker : IsPullback c (lineBase _) π 1)
    (O : J → B.left.Opens) (sec : ∀ i, (O i).toScheme ⟶ G.left)
    (Z : Over (Spec (.of R))) (e : B ≅ (Over.pullback (goodOpenSpec R K)).obj Z)
    (m : actionRankIndex K) (β : Spec (.of (actionRankRing m)) ⟶ Spec (.of R))
    (u : S ⟶ Spec (.of (actionRankRing m))) (s : S ⟶ Z.left)
    (q : P ⟶ (schemeTorus R L).left) (hp : IsPullback p q (s ≫ Z.hom) (schemeTorus R L).hom)
    (A : Z.left.Opens) (i j : J)
    (d : pullback β (descendStageX Z.hom (schemeTorus R L).hom A) ⟶
      pullback β (descendStageX Z.hom (schemeTorus R L).hom A))
    (edge : descendEdgeProof c O sec Z e m β A i j d)
    (graph : ∀ l : W.left ⟶ (descendDouble p U i j).toScheme,
      let f := l ≫ (descendDouble p U i j).ι
      descendActionGraph β Z.hom (schemeTorus R L).hom A d (f ≫ p ≫ u) (f ≫ p ≫ s) (f ≫ q)
        (l ≫ t i j ≫ (descendDouble p U j i).ι ≫ q))
    (a : W.left ⟶ (descendPatch p U i).toScheme)
    (b : W.left ⟶ (descendPatch p U j).toScheme)
    (h : a ≫ (descendPatch p U i).ι ≫ p = b ≫ (descendPatch p U j).ι ≫ p)
    (base : W ⟶ B)
    (hχ : (a ≫ (descendPatch p U i).ι) ≫ p ≫ u = W.hom ≫ descendTailBase m)
    (hr : (base ≫ e.hom).left ≫ pullback.fst Z.hom (goodOpenSpec R K) =
      (a ≫ (descendPatch p U i).ι) ≫ p ≫ s)
    (g w : W ⟶ G)
    (hx : descendFiberValue c O sec base i ((a ≫ (descendPatch p U i).ι) ≫ q) g)
    (hz : descendFiberValue c O sec base j (b ≫ (descendPatch p U j).ι ≫ q) w) :
    let D := (descendProductAtlas p U t overBase diagonal inverse law).glue
    a ≫ D.ι i = b ≫ D.ι j ↔ g = w := by
  intro D
  obtain ⟨l,hl,cmp⟩ := descendGlueCompare p U t overBase diagonal inverse law q hp i j a b h
  have hg := graph l
  dsimp only at hg
  rw [hl] at hg
  exact cmp.trans (descendFiberCompare ker O sec Z e m β A i j d edge base _ _ hχ hr _ _ _ g w hg hx hz)

#print axioms descendGlueFiberCompare
end
end Q484.HeightFull
