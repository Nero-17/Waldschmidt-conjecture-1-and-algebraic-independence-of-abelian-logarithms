import Q484.HeightFull.ActualBostArrowAdd
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Curve Q484.Rank
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {K L : Type} [Field K] [Field L] [Algebra K L] {A : AbelianVariety K}
  {E F : VectorExtension A} {b : Fin F.degree → L}

theorem actualBostArrowAddCover (E : VectorExtension A) {W : Over (Spec (.of K))}
    (q : W ⟶ A.variety) :
    ∃ (P : Over (Spec (.of K))) (p : P ⟶ W) (e : P ⟶ E.total),
      Flat p.left ∧ Surjective p.left ∧ QuasiCompact p.left ∧ e ≫ E.projection = p ≫ q ∧
      ∀ (T : Over (Spec (.of K))) (a : T ⟶ W) (x : T ⟶ E.total), x ≫ E.projection = a ≫ q →
        ∃ i : T ⟶ P, i ≫ p = a ∧ i ≫ e = x := by
  let P := Over.mk (pullback.snd E.projection.left q.left ≫ W.hom)
  let p : P ⟶ W := Over.homMk (pullback.snd _ _) rfl
  let e : P ⟶ E.total := Over.homMk (pullback.fst E.projection.left q.left) (by
    change pullback.fst E.projection.left q.left ≫ E.total.hom = pullback.snd _ _ ≫ W.hom
    rw [← Over.w E.projection,← Category.assoc,pullback.condition,Category.assoc,Over.w])
  haveI : QuasiCompact E.projection.left := by
    haveI : QuasiCompact (E.projection.left ≫ A.variety.hom) := by rw [Over.w]; infer_instance
    exact QuasiCompact.of_comp E.projection.left A.variety.hom
  refine ⟨P,p,e,?_,?_,?_,Over.OverMorphism.ext pullback.condition,?_⟩
  · change Flat (pullback.snd E.projection.left q.left)
    infer_instance
  · change Surjective (pullback.snd E.projection.left q.left)
    infer_instance
  · change QuasiCompact (pullback.snd E.projection.left q.left)
    infer_instance
  intro T a x hx
  have hh : x.left ≫ E.projection.left = a.left ≫ q.left := congrArg (fun m => m.left) hx
  let i : T ⟶ P := Over.homMk (pullback.lift _ _ hh) (by
    change pullback.lift _ _ hh ≫ pullback.snd _ _ ≫ W.hom = T.hom
    rw [pullback.lift_snd_assoc,Over.w])
  exact ⟨i,Over.OverMorphism.ext (pullback.lift_snd _ _ hh),Over.OverMorphism.ext (pullback.lift_fst _ _ hh)⟩

theorem actualBostArrowAddDouble (E : VectorExtension A) {W : Over (Spec (.of K))}
    (q r : W ⟶ A.variety) :
    ∃ (P : Over (Spec (.of K))) (p : P ⟶ W) (e f : P ⟶ E.total),
      EffectiveEpi p.left ∧ e ≫ E.projection = p ≫ q ∧ f ≫ E.projection = p ≫ r ∧
      ∀ (T : Over (Spec (.of K))) (a : T ⟶ W) (x y : T ⟶ E.total), x ≫ E.projection = a ≫ q →
        y ≫ E.projection = a ≫ r → ∃ i : T ⟶ P, i ≫ p = a ∧ i ≫ e = x ∧ i ≫ f = y := by
  obtain ⟨U,u,e,hu,hu',hu'',he,li⟩ := actualBostArrowAddCover E q
  obtain ⟨P,v,f,hv,hv',hv'',hf,lj⟩ := actualBostArrowAddCover E (u ≫ r)
  refine ⟨P,v ≫ u,v ≫ e,f,?_,by rw [Category.assoc,he,Category.assoc],by rw [hf,Category.assoc],?_⟩
  · change EffectiveEpi (v.left ≫ u.left)
    infer_instance
  intro T a x y hx hy
  obtain ⟨i,hi,hx'⟩ := li T a x hx
  obtain ⟨j,hj,hy'⟩ := lj T i y (by rw [← Category.assoc,hi,hy])
  exact ⟨j,by rw [← Category.assoc,hj,hi],by rw [← Category.assoc,hj,hx'],hy'⟩
end
end Q484.HeightFull
