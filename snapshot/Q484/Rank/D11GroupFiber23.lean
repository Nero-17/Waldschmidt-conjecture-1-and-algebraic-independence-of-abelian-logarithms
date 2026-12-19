import Q484.Rank.D11GroupImage23
import Q484.Rank.D11FiberReduced23

namespace Q484.Rank
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Q484.Geometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
local notation "Ω" => AlgebraicClosure ℚ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

private theorem d11AffineDown23 {R : CommRingCat.{0}} (g : Spec R ⟶ Spec (.of ℚ))
    [hr : AlgebraicGeometry.IsReduced (pullback (fieldSpecMap ℚ Ω) g)] :
    AlgebraicGeometry.IsReduced (Spec R) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective g
  letI : Algebra ℚ R := φ.hom.toAlgebra
  have ht : AlgebraicGeometry.IsReduced (Spec (.of (TensorProduct ℚ Ω R))) :=
    isReduced_of_isOpenImmersion (pullbackSpecIso ℚ Ω R).inv
  haveI : _root_.IsReduced (TensorProduct ℚ Ω R) := (affine_isReduced_iff _).mp ht
  apply (affine_isReduced_iff R).mpr
  exact isReduced_of_injective
    (Algebra.TensorProduct.includeRight : R →ₐ[ℚ] TensorProduct ℚ Ω R)
    (Algebra.TensorProduct.includeRight_injective (algebraMap ℚ Ω).injective)

theorem d11FiberDown23 {Z : Scheme.{0}} (f : Z ⟶ Spec (.of ℚ))
    [AlgebraicGeometry.IsReduced (pullback f (fieldSpecMap ℚ Ω))] :
    AlgebraicGeometry.IsReduced Z := by
  haveI : AlgebraicGeometry.IsReduced (pullback (fieldSpecMap ℚ Ω) f) :=
    isReduced_of_isOpenImmersion (pullbackSymmetry (fieldSpecMap ℚ Ω) f).hom
  rw [AlgebraicGeometry.IsReduced.iff_of_openCover Z Z.affineCover]
  intro j
  let a := Z.affineCover.f j
  haveI : AlgebraicGeometry.IsReduced
      (pullback a (pullback.snd (fieldSpecMap ℚ Ω) f)) :=
    isReduced_of_isOpenImmersion (pullback.snd a (pullback.snd (fieldSpecMap ℚ Ω) f))
  haveI : AlgebraicGeometry.IsReduced (pullback (pullback.snd (fieldSpecMap ℚ Ω) f) a) :=
    isReduced_of_isOpenImmersion (pullbackSymmetry (pullback.snd (fieldSpecMap ℚ Ω) f) a).hom

  haveI : AlgebraicGeometry.IsReduced (pullback (fieldSpecMap ℚ Ω) (a ≫ f)) :=
    isReduced_of_isOpenImmersion (pullbackLeftPullbackSndIso (fieldSpecMap ℚ Ω) f a).inv
  exact d11AffineDown23 (a ≫ f)

theorem d11ProductDown23 (X : Over (Spec (.of ℚ)))
    [AlgebraicGeometry.IsReduced X.left] [LocallyOfFiniteType X.hom] :
    AlgebraicGeometry.IsReduced (X ⊗ X).left := by
  let F := Over.pullback (fieldSpecMap ℚ Ω)
  haveI : AlgebraicGeometry.IsReduced ((Over.forget (Spec (.of Ω))).obj (F.obj X ⊗ F.obj X)) :=
    (d11FiberReduced23 X).2
  haveI : AlgebraicGeometry.IsReduced (pullback (X ⊗ X).hom (fieldSpecMap ℚ Ω)) :=
    isReduced_of_isOpenImmersion
      ((Over.forget _).mapIso (Functor.Monoidal.μIso F X X)).inv
  exact d11FiberDown23 (X ⊗ X).hom

theorem d11GroupFiber23 (A : AbelianVariety ℚ) {X : Over (Spec (.of ℚ))}
    (i : X ⟶ A.variety) [IsClosedImmersion i.left]
    [AlgebraicGeometry.IsReduced X.left]
    (H : AddSubgroup (A.pointsOver Ω))
    (hr : ∀ x : A.pointsOver Ω, x ∈ H ↔
      ∃ y : Over.mk (fieldSpecMap ℚ Ω) ⟶ X, y ≫ i = x.toMul) :
    ∃ (_ : GrpObj X) (_ : IsCommMonObj X), IsMonHom i := by
  have ht : LocallyOfFiniteType X.hom := by rw [← Over.w i]; infer_instance
  have hp : LocallyOfFiniteType (X ⊗ X).hom := by
    change LocallyOfFiniteType (pullback.fst X.hom X.hom ≫ X.hom)
    infer_instance
  have hu : LocallyOfFiniteType (𝟙_ (Over (Spec (.of ℚ)))).hom := by
    change LocallyOfFiniteType (𝟙 (Spec (.of ℚ)))
    infer_instance
  have hunit : AlgebraicGeometry.IsReduced (𝟙_ (Over (Spec (.of ℚ)))).left := by
    change AlgebraicGeometry.IsReduced (Spec (.of ℚ))
    exact (affine_isReduced_iff _).mpr (inferInstanceAs (_root_.IsReduced ℚ))
  have hprod := d11ProductDown23 X
  have mem (y : Over.mk (fieldSpecMap ℚ Ω) ⟶ X) :
      Additive.ofMul (y ≫ i) ∈ H := (hr _).mpr ⟨y,rfl⟩
  apply d11GroupCancel23 i
  · apply d11GeometricRange23
    intro y
    rw [MonObj.comp_one]
    exact (hr 0).mp H.zero_mem
  · apply d11GeometricRange23
    intro y
    rw [GrpObj.comp_inv]
    exact (hr _).mp (H.neg_mem (mem y))
  · apply d11GeometricRange23
    intro y
    rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc]
    exact (hr _).mp (H.add_mem (mem (y ≫ fst X X)) (mem (y ≫ snd X X)))

#print axioms d11GroupFiber23
end Q484.Rank
