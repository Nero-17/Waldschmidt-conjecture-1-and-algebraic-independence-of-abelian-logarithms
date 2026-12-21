import Q484.HeightFull.DescendStageEqual
import Q484.HeightFull.ActionRankFlatProducts
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem descendPairProjection {K R : Type} [Field K] [NumberField K] [CommRing R]
    [Algebra R K] (j : actionRankIndex K) (β : Spec (.of (actionRankRing j)) ⟶ Spec (.of R))
    (J : Type) (Z : Over (Spec (.of R))) [Flat Z.hom] [IsSeparated Z.hom]
    (A : Z.left.Opens) :
    let u := A.ι ≫ Z.hom
    let v := (schemeTorus R J).hom
    let x := pullback.fst u v ≫ u
    let b := goodOpenSpec R K
    ∀ (p : pullback b x ⟶ pullback β x) (d : pullback β x ⟶ pullback β x)
      (a : pullback b x ⟶ pullback b x) (w : pullback b x ⟶ pullback b u),
      IsPullback p (pullback.fst b x) (pullback.fst β x) (descendTailBase j) →
      p ≫ pullback.snd β x = pullback.snd b x →
      d ≫ pullback.fst β x = pullback.fst β x → p ≫ d = a ≫ p →
      w ≫ pullback.snd b u = pullback.snd b x ≫ pullback.fst u v → a ≫ w = w →
      d ≫ pullback.snd β x ≫ pullback.fst u v = pullback.snd β x ≫ pullback.fst u v := by
  intro u v x b p d a w hp hs hd he hw ha
  have hv : Flat v := (actionRankFlatProducts Z J).2.2
  have hu : Flat u := by unfold u; infer_instance
  have hsep : IsSeparated u := by unfold u; infer_instance
  have hx : Flat x := by unfold x; infer_instance
  apply descendStageEqual j hp u
  · simp only [Category.assoc]
    change d ≫ pullback.snd β x ≫ x = pullback.snd β x ≫ x
    rw [← pullback.condition,← Category.assoc,hd]
  · rw [← Category.assoc,he,Category.assoc,← Category.assoc p,hs,← hw,← Category.assoc,ha]

#print axioms descendPairProjection
end Q484.HeightFull
