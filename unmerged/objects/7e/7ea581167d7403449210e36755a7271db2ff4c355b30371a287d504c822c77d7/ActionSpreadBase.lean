import Q484.HeightFull.GoodOpenKernel
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height

set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
variable {R O I : Type} [CommRing R] [CommRing O]
    (b : R →+* O) {X Y Z D : Over (Spec (.of R))}
    [GrpObj Y] [IsCommMonObj Y] [GrpObj Z] [IsCommMonObj Z]

theorem actionSpreadBaseOver (π : X ⟶ Z) (pr : I → (Z ⟶ Y))
    (fan : IsLimit (Fan.mk (f := fun _ : I => Y) Z pr))
    (incl : D ⟶ X) (t : D ⟶ Over.mk (𝟙 (Spec (.of R)))) (sq : IsPullback incl t π 1)
    {D' : Over (Spec (.of O))} (e : D' ≅ (Over.pullback (Spec.map (CommRingCat.ofHom b))).obj D)
    (sections : let F := Over.pullback (Spec.map (CommRingCat.ofHom b))
      ∀ y : (F.obj Z).left, ∃ U : (F.obj Z).left.Opens, y ∈ U ∧
        ∃ s : U.toScheme ⟶ (F.obj X).left, s ≫ (F.map π).left = U.ι)
    (N : ℕ) (hN : IsUnit (N : O)) [IsFinite (modelMultiply Y N).left]
    [Etale (modelMultiply ((Over.pullback (invertMultiply R N)).obj Y) N).left] :
    let F := Over.pullback (Spec.map (CommRingCat.ofHom b))
    Nonempty (IsLimit (Fan.mk (f := fun _ : I => F.obj Y) (F.obj Z) (fun s => F.map (pr s)))) ∧
    (∀ y : (F.obj Z).left, ∃ U : (F.obj Z).left.Opens, y ∈ U ∧
      ∃ s : U.toScheme ⟶ (F.obj X).left, s ≫ (F.map π).left = U.ι) ∧
    IsPullback (e.hom ≫ F.map incl) (e.hom ≫ F.map t ≫ (Functor.Monoidal.εIso F).inv)
      (F.map π) (1 : Over.mk (𝟙 (Spec (.of O))) ⟶ _) ∧
    IsFinite (modelMultiply (F.obj Y) N).left ∧ Etale (modelMultiply (F.obj Y) N).left := by
  let f := Spec.map (CommRingCat.ofHom b)
  exact ⟨⟨baseChangeFan f pr fan⟩,
    sections,
    baseChangeKernel f π incl t sq e, goodOpenMultiply_finite f Y N, goodOpenMultiply_unit b Y N hN⟩

#print axioms actionSpreadBaseOver

theorem actionSpreadBase (π : X ⟶ Z) (pr : I → (Z ⟶ Y))
    (fan : IsLimit (Fan.mk (f := fun _ : I => Y) Z pr))
    (incl : D ⟶ X) (t : D ⟶ Over.mk (𝟙 (Spec (.of R)))) (sq : IsPullback incl t π 1)
    {D' : Over (Spec (.of O))} (e : D' ≅ (Over.pullback (Spec.map (CommRingCat.ofHom b))).obj D)
    (sections : ∀ y : Z.left, ∃ U : Z.left.Opens, y ∈ U ∧
      ∃ s : U.toScheme ⟶ X.left, s ≫ π.left = U.ι)
    (N : ℕ) (hN : IsUnit (N : O)) [IsFinite (modelMultiply Y N).left]
    [Etale (modelMultiply ((Over.pullback (invertMultiply R N)).obj Y) N).left] :
    let F := Over.pullback (Spec.map (CommRingCat.ofHom b))
    Nonempty (IsLimit (Fan.mk (f := fun _ : I => F.obj Y) (F.obj Z) (fun s => F.map (pr s)))) ∧
    (∀ y : (F.obj Z).left, ∃ U : (F.obj Z).left.Opens, y ∈ U ∧
      ∃ s : U.toScheme ⟶ (F.obj X).left, s ≫ (F.map π).left = U.ι) ∧
    IsPullback (e.hom ≫ F.map incl) (e.hom ≫ F.map t ≫ (Functor.Monoidal.εIso F).inv)
      (F.map π) (1 : Over.mk (𝟙 (Spec (.of O))) ⟶ _) ∧
    IsFinite (modelMultiply (F.obj Y) N).left ∧ Etale (modelMultiply (F.obj Y) N).left := by
  let f := Spec.map (CommRingCat.ofHom b)
  exact actionSpreadBaseOver b π pr fan incl t sq e (baseChangeSections f π sections) N hN

#print axioms actionSpreadBase
end Q484.Height
