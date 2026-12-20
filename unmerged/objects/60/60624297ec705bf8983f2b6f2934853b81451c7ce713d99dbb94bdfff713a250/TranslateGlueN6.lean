import Q484.Unnumbered.TranslateCoverN6

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory TopologicalSpace
namespace Q484.Unnumbered
noncomputable section
universe u v

variable {K : Type u} [Field K] [IsAlgClosed K]

set_option backward.isDefEq.respectTransparency false in
theorem glueAtRationalPointsN6 {X Y : Scheme.{u}}
    (s : X ⟶ Spec (.of K)) (t : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType s] [LocallyOfFiniteType t] [IsSeparated t] [IsReduced X]
    (V : X.OpenCover.{v}) (g : ∀ i, V.X i ⟶ Y)
    (base : ∀ i, g i ≫ t = V.f i ≫ s)
    (compat : ∀ i j (p : Spec (.of K) ⟶ V.X i) (q : Spec (.of K) ⟶ V.X j),
      p ≫ V.f i ≫ s = 𝟙 _ → p ≫ V.f i = q ≫ V.f j → p ≫ g i = q ≫ g j) :
    ∃! f : X ⟶ Y, f ≫ t = s ∧ ∀ i, V.f i ≫ f = g i := by
  have agree (i j : V.I₀) : pullback.fst (V.f i) (V.f j) ≫ g i =
      pullback.snd (V.f i) (V.f j) ≫ g j := by
    let a := pullback.fst (V.f i) (V.f j)
    let b := pullback.snd (V.f i) (V.f j)
    have ab : a ≫ V.f i = b ≫ V.f j := pullback.condition
    letI : IsReduced (pullback (V.f i) (V.f j)) := isReduced_of_isOpenImmersion a
    letI : LocallyOfFiniteType ((a ≫ g i) ≫ t) := by
      rw [Category.assoc, base]
      infer_instance
    change a ≫ g i = b ≫ g j
    refine ext_of_apply_eq t Set.univ isOpen_univ.isLocallyClosed dense_univ ?_ ?_
    · intro x _ hx
      let p := pointOfClosedPoint ((a ≫ g i) ≫ t) x hx
      have h : p ≫ (a ≫ g i) ≫ t = 𝟙 _ := pointOfClosedPoint_comp _ _ _
      have e := compat i j (p ≫ a) (p ≫ b) (by simpa [base] using h)
        (by simp only [Category.assoc, ab])
      rw [Category.assoc, Category.assoc] at e
      have ep := congrArg (fun r : Spec (.of K) ⟶ Y => r (IsLocalRing.closedPoint K)) e
      simpa only [Scheme.Hom.comp_apply, p, pointOfClosedPoint_apply] using ep
    · simp only [Category.assoc, base, reassoc_of% ab]
  refine ⟨V.glueMorphisms g agree, ⟨?_, V.ι_glueMorphisms g agree⟩, ?_⟩
  · apply V.hom_ext
    intro i
    rw [← Category.assoc, V.ι_glueMorphisms, base]
  · intro f hf
    apply V.hom_ext
    intro i
    rw [hf.2 i, V.ι_glueMorphisms]

variable (A : Over (Spec (.of K))) [GrpObj A]

def translatedOpenN6 (U : A.left.Opens) (a : 𝟙_ (Over (Spec (.of K))) ⟶ A) :
    A.left.Opens :=
  ⟨(leftShiftN6 a).hom.left '' (U : Set A.left),
    ((Over.forget _).mapIso (leftShiftN6 a)).schemeIsoToHomeo.isOpenMap _ U.isOpen⟩

set_option backward.isDefEq.respectTransparency false in
theorem translateGlueN6 [LocallyOfFiniteType A.hom] [IsReduced A.left]
    (U : A.left.Opens) (hne : (U : Set A.left).Nonempty)
    {Y : Scheme.{u}} (t : Y ⟶ Spec (.of K)) [LocallyOfFiniteType t] [IsSeparated t]
    (g : ∀ a, (translatedOpenN6 A U a).toScheme ⟶ Y)
    (base : ∀ a, g a ≫ t = (translatedOpenN6 A U a).ι ≫ A.hom)
    (compat : ∀ a b (p : Spec (.of K) ⟶ (translatedOpenN6 A U a).toScheme)
      (q : Spec (.of K) ⟶ (translatedOpenN6 A U b).toScheme),
      p ≫ (translatedOpenN6 A U a).ι ≫ A.hom = 𝟙 _ →
      p ≫ (translatedOpenN6 A U a).ι = q ≫ (translatedOpenN6 A U b).ι →
      p ≫ g a = q ≫ g b) :
    ∃! f : A.left ⟶ Y, f ≫ t = A.hom ∧ ∀ a, (translatedOpenN6 A U a).ι ≫ f = g a := by
  have cover : IsOpenCover (translatedOpenN6 A U) := by
    change (⨆ a, translatedOpenN6 A U a) = ⊤
    apply top_unique
    intro x _
    rw [Opens.mem_iSup]
    exact Set.mem_iUnion.mp (show x ∈ ⋃ a, (leftShiftN6 (A := A) a).hom.left '' (U : Set A.left)
      from (schemeTranslateCoverN6 A U.isOpen hne).symm ▸ Set.mem_univ x)
  exact glueAtRationalPointsN6 A.hom t (A.left.openCoverOfIsOpenCover _ cover) g base compat

#print axioms translateGlueN6
end
end Q484.Unnumbered
