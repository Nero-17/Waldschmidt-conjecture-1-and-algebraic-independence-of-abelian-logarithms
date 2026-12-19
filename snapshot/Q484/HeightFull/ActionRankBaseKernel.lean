import Mathlib
open CategoryTheory CategoryTheory.Limits
namespace Q484.HeightFull

theorem actionRankBaseKernel {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {X Y T U : C} (p : X ⟶ Y) (i : T ⟶ X)
    (o : U ⟶ Y) (l : T ⟶ U) [HasPullback p o]
    [PreservesLimit (cospan p o) F]
    (h : i ≫ p = l ≫ o)
    (ker : IsPullback (F.map i) (F.map l) (F.map p) (F.map o)) :
    IsIso (F.map (pullback.lift i l h)) := by
  have sq := (IsPullback.of_hasPullback p o).map F
  let g := ker.lift _ _ sq.w
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply ker.hom_ext
    · rw [Category.assoc, show g ≫ F.map i = _ from ker.lift_fst _ _ sq.w,
        ← F.map_comp, pullback.lift_fst, Category.id_comp]
    · rw [Category.assoc, show g ≫ F.map l = _ from ker.lift_snd _ _ sq.w,
        ← F.map_comp, pullback.lift_snd, Category.id_comp]
  · apply sq.hom_ext
    · rw [Category.assoc, ← F.map_comp, pullback.lift_fst, Category.id_comp]
      exact ker.lift_fst _ _ sq.w
    · rw [Category.assoc, ← F.map_comp, pullback.lift_snd, Category.id_comp]
      exact ker.lift_snd _ _ sq.w

#print axioms actionRankBaseKernel
end Q484.HeightFull
