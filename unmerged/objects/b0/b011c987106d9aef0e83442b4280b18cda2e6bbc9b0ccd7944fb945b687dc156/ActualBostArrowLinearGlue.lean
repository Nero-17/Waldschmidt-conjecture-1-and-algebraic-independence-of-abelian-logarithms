import Q484.HeightFull.ActualArrowDescendBase
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} {E F : VectorExtension A}

noncomputable def actualBostInc {T : Over (Spec (.of K))} (V : T.left.OpenCover.{0}) (i : V.I₀) :
    Over.mk (V.f i ≫ T.hom) ⟶ T := Over.homMk (V.f i) rfl

variable (P : ∀ {T : Over (Spec (.of K))}, (T ⟶ Over.mk (fieldSpecMap K L)) →
    (T ⟶ E.total) → (T ⟶ F.total) → Prop)
    (pull : ∀ {T U : Over (Spec (.of K))} {s x y}, P (T := T) s x y →
      ∀ a : U ⟶ T, P (a ≫ s) (a ≫ x) (a ≫ y))
    (unique : ∀ {T : Over (Spec (.of K))} {s x y y'}, P (T := T) s x y → P s x y' → y = y')
    (cover : ∀ (T : Over (Spec (.of K))) (s : T ⟶ Over.mk (fieldSpecMap K L)) (x : T ⟶ E.total),
      ∃ V : T.left.OpenCover.{0}, ∀ i : V.I₀, ∃ y, P (actualBostInc V i ≫ s) (actualBostInc V i ≫ x) y)

include pull unique cover in
theorem actualBostGlueLocal (T : Over (Spec (.of K))) (s : T ⟶ Over.mk (fieldSpecMap K L)) (x : T ⟶ E.total) :
    ∃ f : T ⟶ F.total, ∀ {U : Over (Spec (.of K))} (a : U ⟶ T) (y : U ⟶ F.total),
      P (a ≫ s) (a ≫ x) y → a ≫ f = y := by
  obtain ⟨V,hV⟩ := cover T s x
  choose g hg using hV
  have comp {U : Over (Spec (.of K))} (a : U ⟶ T) (y : U ⟶ F.total)
      (hy : P (a ≫ s) (a ≫ x) y) (i : V.I₀) {D : Over (Spec (.of K))}
      (j : D ⟶ U) (k : D ⟶ Over.mk (V.f i ≫ T.hom))
      (eq : j ≫ a = k ≫ actualBostInc V i) : j ≫ y = k ≫ g i := by
    have h := pull hy j
    rw [← Category.assoc,← Category.assoc,eq,Category.assoc,Category.assoc] at h
    exact unique h (pull (hg i) k)
  have agree (i j : V.I₀) : pullback.fst (V.f i) (V.f j) ≫ (g i).left =
      pullback.snd (V.f i) (V.f j) ≫ (g j).left := by
    let D := Over.mk (pullback.fst (V.f i) (V.f j) ≫ V.f i ≫ T.hom)
    let a : D ⟶ Over.mk (V.f i ≫ T.hom) := Over.homMk (pullback.fst _ _) rfl
    let c : D ⟶ Over.mk (V.f j ≫ T.hom) := Over.homMk (pullback.snd _ _) (by
      exact (pullback.condition_assoc (f := V.f i) (g := V.f j) T.hom).symm)
    exact congrArg (fun m : D ⟶ F.total => m.left)
      (comp _ _ (hg i) j a c (Over.OverMorphism.ext pullback.condition))
  let f := V.glueMorphisms (fun i => (g i).left) agree
  have hf : f ≫ F.total.hom = T.hom := by
    apply V.hom_ext
    intro i
    unfold f
    rw [← Category.assoc,V.ι_glueMorphisms,Over.w]
    rfl
  refine ⟨Over.homMk f hf,?_⟩
  intro U a y hy
  apply Over.OverMorphism.ext
  apply (V.pullback₁ a.left).hom_ext
  intro i
  change pullback.fst a.left (V.f i) ≫ a.left ≫ f = pullback.fst a.left (V.f i) ≫ y.left
  let D := Over.mk (pullback.fst a.left (V.f i) ≫ U.hom)
  let j : D ⟶ U := Over.homMk (pullback.fst _ _) rfl
  let k : D ⟶ Over.mk (V.f i ≫ T.hom) := Over.homMk (pullback.snd _ _) (by
    change pullback.snd a.left (V.f i) ≫ V.f i ≫ T.hom = pullback.fst a.left (V.f i) ≫ U.hom
    rw [← pullback.condition_assoc,Over.w])
  have e := comp a y hy i j k (Over.OverMorphism.ext pullback.condition)
  unfold f
  rw [← Category.assoc,pullback.condition,Category.assoc,V.ι_glueMorphisms]
  exact congrArg (fun m : D ⟶ F.total => m.left) e.symm
end Q484.HeightFull


