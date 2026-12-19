import Q484.HeightFull.ModelMultiply
import Q484.HeightFull.BaseChangeKernel

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height

variable {R O : Type} [CommRing R] [CommRing O]
  (f : Spec (.of O) ⟶ Spec (.of R)) (Y : Over (Spec (.of R))) [GrpObj Y] [IsCommMonObj Y]
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

theorem goodOpenMultiply_map (N : ℕ) :
    (Over.pullback f).map (modelMultiply Y N) =
      modelMultiply ((Over.pullback f).obj Y) N := by
  induction N with
  | zero =>
    simp only [modelMultiply, zero_smul]
    change (Over.pullback f).map (1 : Y ⟶ Y) = 1
    rw [Functor.map_one]
  | succ N ih =>
    simp only [modelMultiply, succ_nsmul]
    change (Over.pullback f).map (modelMultiply Y N * 𝟙 Y) =
      modelMultiply ((Over.pullback f).obj Y) N * 𝟙 _
    rw [Functor.map_mul, CategoryTheory.Functor.map_id, ih]

theorem goodOpenMultiply_finite (N : ℕ) [IsFinite (modelMultiply Y N).left] :
    IsFinite (modelMultiply ((Over.pullback f).obj Y) N).left := by
  rw [← goodOpenMultiply_map]
  exact MorphismProperty.of_isPullback (P := @IsFinite)
    (Q484.Spread.baseChangeSquare f (modelMultiply Y N)).flip inferInstance

theorem goodOpenMultiply_etale (N : ℕ) [Etale (modelMultiply Y N).left] :
    Etale (modelMultiply ((Over.pullback f).obj Y) N).left := by
  rw [← goodOpenMultiply_map]
  exact MorphismProperty.of_isPullback (P := @Etale)
    (Q484.Spread.baseChangeSquare f (modelMultiply Y N)).flip inferInstance

theorem goodOpenMultiply_etale_away (N : ℕ)
    (u : Spec (.of (Localization.Away (N : R))) ⟶ Spec (.of R))
    (b : Spec (.of O) ⟶ Spec (.of (Localization.Away (N : R))))
    (h : b ≫ u = f)
    [Etale (modelMultiply ((Over.pullback u).obj Y) N).left] :
    Etale (modelMultiply ((Over.pullback f).obj Y) N).left := by
  subst f
  have hu : Etale ((Over.pullback u).map (modelMultiply Y N)).left := by
    rw [goodOpenMultiply_map]
    infer_instance
  rw [← goodOpenMultiply_map]
  let e := (Over.pullbackComp b u).app Y
  have he : ((Over.pullback (b ≫ u)).map (modelMultiply Y N)).left =
      e.hom.left ≫ ((Over.pullback b).map ((Over.pullback u).map (modelMultiply Y N))).left ≫
      e.inv.left := by
    have hw := (Over.pullbackComp b u).hom.naturality (modelMultiply Y N)
    have H : (Over.pullback (b ≫ u)).map (modelMultiply Y N) =
        e.hom ≫ (Over.pullback b).map ((Over.pullback u).map (modelMultiply Y N)) ≫ e.inv := by
      rw [← Category.assoc]
      change _ = ((Over.pullbackComp b u).hom.app Y ≫
        (Over.pullback u ⋙ Over.pullback b).map (modelMultiply Y N)) ≫ _
      rw [← hw, Category.assoc]
      exact (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) e.hom_inv_id.symm)
    exact congrArg CommaMorphism.left H
  have ht : Etale ((Over.pullback b).map ((Over.pullback u).map (modelMultiply Y N))).left :=
    MorphismProperty.of_isPullback (P := @Etale)
      (Q484.Spread.baseChangeSquare b ((Over.pullback u).map (modelMultiply Y N))).flip hu
  rw [he]
  infer_instance

end Q484.Height
