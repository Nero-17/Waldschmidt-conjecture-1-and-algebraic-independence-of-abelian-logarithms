import Q484.HeightFull.ActualArrowDescendEqual
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Curve Q484.Rank
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K : Type} [Field K] {A : AbelianVariety K}
  (E F : VectorExtension A) (L : Type) [Field L] [Algebra K L]
  [CharZero K] [IsAlgClosed L] [Algebra.IsAlgebraic K L]

theorem actualArrowEvaluate (u : ActualArrowOver E F L)
    (f : E.total ⟶ F.total) (hf : actualArrowFirst L E.total ≫ f =
      u.app (actualArrowSecond L E.total) (actualArrowFirst L E.total))
    {T : Over (Spec (.of K))} (s : T ⟶ Over.mk (fieldSpecMap K L))
    (x : T ⟶ E.total) : x ≫ f = u.app s x := by
  have h : x.left ≫ E.total.hom = s.left ≫ fieldSpecMap K L :=
    (Over.w x).trans (Over.w s).symm
  let a : T ⟶ actualArrowTest L E.total := Over.homMk (pullback.lift x.left s.left h) (by
    change pullback.lift x.left s.left h ≫ pullback.fst E.total.hom (fieldSpecMap K L) ≫
      E.total.hom = T.hom
    rw [pullback.lift_fst_assoc, Over.w x])
  have ha : a ≫ actualArrowFirst L E.total = x :=
    Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have hb : a ≫ actualArrowSecond L E.total = s :=
    Over.OverMorphism.ext (pullback.lift_snd _ _ _)
  have he := congrArg (fun z : actualArrowTest L E.total ⟶ F.total => a ≫ z) hf
  dsimp only at he
  rw [← Category.assoc, ha, u.natural, hb, ha] at he
  exact he

theorem actualArrowDescend (h : ∃! u : ActualArrowOver E F L, True) :
    ∃! f : E.arrows F, True := by
  obtain ⟨u,_,hu⟩ := h
  obtain ⟨f,hf⟩ := actualArrowScheme E F L u (fun v => hu v trivial)
  have hp : f ≫ F.projection = E.projection := by
    apply actualArrowCancel L
    rw [← Category.assoc, hf, u.proj]
  have hm : IsMonHom f := by
    apply isMonHom_of_additive f
    intro T x y
    change (x.toMul * y.toMul) ≫ f = (x.toMul ≫ f) * (y.toMul ≫ f)
    apply actualArrowCancel L
    let s := actualArrowSecond L T
    rw [← Category.assoc, MonObj.comp_mul, MonObj.comp_mul, ← Category.assoc,
      ← Category.assoc, actualArrowEvaluate E F L u f hf s,
      actualArrowEvaluate E F L u f hf s, actualArrowEvaluate E F L u f hf s, u.mul]
  refine ⟨⟨f,hm,hp⟩,trivial,?_⟩
  intro g _
  apply Subtype.ext
  change g.val = f
  apply actualArrowCancel L
  rw [hf]
  exact congrArg (fun z : ActualArrowOver E F L =>
    z.app (actualArrowSecond L E.total) (actualArrowFirst L E.total))
    (hu (actualArrowExtend E F L g) trivial)

#print axioms actualArrowDescend
end
end Q484.HeightFull
