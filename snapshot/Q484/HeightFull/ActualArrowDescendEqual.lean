import Q484.HeightFull.ActualArrowDescendBase
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Curve Q484.Rank
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K : Type} [Field K] {A : AbelianVariety K}
  (E F : VectorExtension A) (L : Type) [Field L] [Algebra K L]
  [CharZero K] [IsAlgClosed L] [Algebra.IsAlgebraic K L]

theorem actualArrowEqual (u : ActualArrowOver E F L)
    (hu : ∀ v : ActualArrowOver E F L, v = u)
    {M : Type} [Field M] (a b : Spec (.of M) ⟶ (actualArrowTest L E.total).left)
    (hab : a ≫ (actualArrowFirst L E.total).left = b ≫ (actualArrowFirst L E.total).left) :
    a ≫ (u.app (actualArrowSecond L E.total) (actualArrowFirst L E.total)).left =
    b ≫ (u.app (actualArrowSecond L E.total) (actualArrowFirst L E.total)).left := by
  let T := Over.mk (a ≫ (actualArrowTest L E.total).hom)
  let x : T ⟶ actualArrowTest L E.total := Over.homMk a rfl
  let y : T ⟶ actualArrowTest L E.total := Over.homMk b (by
    change b ≫ (actualArrowTest L E.total).hom = a ≫ (actualArrowTest L E.total).hom
    rw [← Over.w (actualArrowFirst L E.total), ← Category.assoc, ← Category.assoc, hab])
  have hxy : x ≫ actualArrowFirst L E.total = y ≫ actualArrowFirst L E.total :=
    Over.OverMorphism.ext hab
  obtain ⟨σ,hσ⟩ := fieldEmbeddingsConjugate (F := K)
    (x ≫ actualArrowSecond L E.total).left (y ≫ actualArrowSecond L E.total).left
    ((Over.w _).trans (Over.w _).symm)
  have hs : (x ≫ actualArrowSecond L E.total) ≫ galoisArrow σ =
      y ≫ actualArrowSecond L E.total := Over.OverMorphism.ext hσ
  have he : x ≫ u.app (actualArrowSecond L E.total) (actualArrowFirst L E.total) =
      y ≫ u.app (actualArrowSecond L E.total) (actualArrowFirst L E.total) := by
    rw [u.natural, u.natural, ← hs, ← hxy]
    exact congrArg (fun z : ActualArrowOver E F L =>
      z.app (x ≫ actualArrowSecond L E.total) (x ≫ actualArrowFirst L E.total))
      (hu (actualArrowTwist E F L u σ)).symm
  exact congrArg (fun z : T ⟶ F.total => z.left) he

theorem actualArrowScheme (u : ActualArrowOver E F L)
    (hu : ∀ v : ActualArrowOver E F L, v = u) :
    ∃ f : E.total ⟶ F.total, actualArrowFirst L E.total ≫ f =
      u.app (actualArrowSecond L E.total) (actualArrowFirst L E.total) := by
  let p := pullback.fst E.total.hom (fieldSpecMap K L)
  let v := u.app (actualArrowSecond L E.total) (actualArrowFirst L E.total)
  have hw : v.left ≫ F.total.hom = p ≫ E.total.hom := Over.w v
  haveI : EffectiveEpi p := actualArrowCover L E.total
  haveI : AlgebraicGeometry.IsReduced (pullback p p : Scheme) := actualArrowDoubleReduced E L
  have he : pullback.fst p p ≫ v.left = pullback.snd p p ≫ v.left := by
    refine reduced_field_test _ _ F.total.hom ?_ ?_
    · rw [Category.assoc (pullback.fst p p) v.left, Category.assoc (pullback.snd p p) v.left,
        hw, ← Category.assoc (pullback.fst p p) p, pullback.condition, Category.assoc]
    · intro M _ t
      rw [← Category.assoc t (pullback.fst p p) v.left,
        ← Category.assoc t (pullback.snd p p) v.left]
      refine actualArrowEqual E F L u hu (t ≫ pullback.fst p p) (t ≫ pullback.snd p p) ?_
      change (t ≫ pullback.fst p p) ≫ p = (t ≫ pullback.snd p p) ≫ p
      rw [Category.assoc, Category.assoc, pullback.condition]
  obtain ⟨g,hg,_⟩ := descend_effective p v.left he
  have h : g ≫ F.total.hom = E.total.hom := by
    apply (cancel_epi p).mp
    rw [← Category.assoc, hg, hw]
  exact ⟨Over.homMk g h, Over.OverMorphism.ext hg⟩

#print axioms actualArrowScheme
end
end Q484.HeightFull
