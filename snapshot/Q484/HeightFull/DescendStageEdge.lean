import Q484.HeightFull.DescendEdgeRestrict
import Q484.HeightFull.DescendStageEqual
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus Q484.Geometry Q484.JointCrystal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem descendStageEdge {R K J I : Type} [CommRing R] [Field K] [NumberField K] [Algebra R K]
    {G B P F : Over (Spec (.of K))} [GrpObj G] (π : G ⟶ B)
    (c : schemeTorus K J ⟶ G) (U : I → B.left.Opens)
    (sec : ∀ i, (U i).toScheme ⟶ G.left) (i j : I)
    (Z : Over (Spec (.of R))) (e : B ≅ (Over.pullback (goodOpenSpec R K)).obj Z)
    (s t : F ⟶ G) (w : P ⟶ F) (q : P ⟶ schemeTorus K J)
    (a : P.left ⟶ P.left) (ha : a ≫ P.hom = P.hom)
    (hw : a ≫ w.left = w.left)
    (he : a ≫ ((w ≫ s) * (q ≫ c)).left = ((w ≫ t) * (q ≫ c)).left)
    (hst : s ≫ π = t ≫ π)
    (hs : ∃ l : F.left ⟶ (U j).toScheme, l ≫ (U j).ι = (s ≫ π).left ∧ s.left = l ≫ sec j)
    (ht : ∃ l : F.left ⟶ (U i).toScheme, l ≫ (U i).ι = (t ≫ π).left ∧ t.left = l ≫ sec i)
    (m : actionRankIndex K) {X : Scheme.{0}} {x : X ⟶ Spec (.of (actionRankRing m))}
    (p : P.left ⟶ X) (d : X ⟶ X) (hp : IsPullback p P.hom x (descendTailBase m))
    (hd : p ≫ d = a ≫ p) (r : X ⟶ Z.left) (v : X ⟶ (schemeTorus R J).left)
    (hr : w.left ≫ (s ≫ π ≫ e.hom).left ≫ pullback.fst Z.hom (goodOpenSpec R K) = p ≫ r)
    (hv : q.left ≫ Spec.map (CommRingCat.ofHom (torusScalar R K J)) = p ≫ v)
    (W : Over (Spec (.of K))) (g : W.left ⟶ X) (hg : g ≫ x = W.hom ≫ descendTailBase m) :
    ∃ base : W ⟶ B, (base ≫ e.hom).left ≫ pullback.fst Z.hom (goodOpenSpec R K) = g ≫ r ∧
      descendFiberEdge c U sec base i j (g ≫ v) (g ≫ d ≫ v) := by
  let l : W ⟶ P := Over.homMk (hp.lift _ _ hg) (hp.lift_snd _ _ hg)
  have hl : l.left ≫ p = g := hp.lift_fst _ _ hg
  refine ⟨l ≫ w ≫ s ≫ π,?_,?_⟩
  · rw [Category.assoc,Category.assoc,Category.assoc]
    change (l.left ≫ w.left ≫ (s ≫ π ≫ e.hom).left) ≫ _ = _
    rw [Category.assoc,Category.assoc,hr,← Category.assoc,hl]
  · have h := descendEdgeRestrict (R := R) π c U sec i j s t w q a ha hw he hst hs ht
      l (l ≫ w ≫ s ≫ π) rfl
    dsimp only at h
    rw [hv,← Category.assoc l.left p,hl,← Category.assoc a p,← hd,
      Category.assoc p,← Category.assoc l.left p,hl] at h
    exact h

#print axioms descendStageEdge
end Q484.HeightFull
