import Q484.HeightFull.GoodOpenMultiply
import Q484.HeightFull.LineComplement

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height

set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
variable {R O I J : Type} [CommRing R] [CommRing O]
    (b : R →+* O) {X Y Z D : Over (Spec (.of R))}
    [GrpObj Y] [IsCommMonObj Y] [GrpObj Z] [IsCommMonObj Z]

noncomputable abbrev invertMultiply (R : Type) [CommRing R] (N : ℕ) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (N : R))))

theorem goodOpenMultiply_unit (Y : Over (Spec (.of R))) [GrpObj Y] [IsCommMonObj Y]
    (N : ℕ) (hN : IsUnit (N : O))
    [Etale (modelMultiply ((Over.pullback (invertMultiply R N)).obj Y) N).left] :
    Etale (modelMultiply ((Over.pullback (Spec.map (CommRingCat.ofHom b))).obj Y) N).left := by
  have hu : IsUnit (b (N : R)) := by rwa [map_natCast]
  let c : Localization.Away (N : R) →+* O := IsLocalization.Away.lift (N : R) hu
  apply goodOpenMultiply_etale_away _ Y N (invertMultiply R N) (Spec.map (CommRingCat.ofHom c))
  unfold invertMultiply
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (IsLocalization.Away.lift_eq _ hu)))

theorem goodOpenKernel [Finite J] (π : X ⟶ Z) (pr : I → (Z ⟶ Y))
    (fan : IsLimit (Fan.mk (f := fun _ : I => Y) Z pr))
    (E L : J → Over Z.left) (zero : ∀ j, Z.left ⟶ (E j).left)
    (hz : ∀ j, zero j ≫ (E j).hom = 𝟙 Z.left)
    (i : ∀ j, L j ⟶ E j) [∀ j, IsOpenImmersion (i j).left]
    (complement : ∀ j, Set.range (i j).left = (Set.range (zero j))ᶜ)
    (lp : ∀ j, Over.mk π.left ⟶ L j)
    (lf : IsLimit (Fan.mk (f := L) (Over.mk π.left) lp))
    (charts : ∀ j, ∀ y : Z.left, ∃ U : Z.left.Opens, y ∈ U ∧ LineChart (E j) (zero j) U)
    (incl : D ⟶ X) (t : D ⟶ Over.mk (𝟙 (Spec (.of R)))) (sq : IsPullback incl t π 1)
    {D' : Over (Spec (.of O))} (e : D' ≅ (Over.pullback (Spec.map (CommRingCat.ofHom b))).obj D)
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
    baseChangeSections f π (line_complement_product_sections π E L zero hz i complement lp lf charts),
    baseChangeKernel f π incl t sq e, goodOpenMultiply_finite f Y N, goodOpenMultiply_unit b Y N hN⟩

end Q484.Height
