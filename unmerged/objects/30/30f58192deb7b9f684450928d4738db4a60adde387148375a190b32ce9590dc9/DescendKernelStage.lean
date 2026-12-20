import Q484.HeightFull.ActionRankLocalizeLimit
import Q484.HeightFull.ActionRankBaseKernel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency false

/-- The generic comparison has an inverse with two finite equations.
The inverse targets the chosen pullback after base change. -/
theorem descendKernelGeneric {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {X Y T U : C} (p : X ⟶ Y) (i : T ⟶ X)
    (o : U ⟶ Y) (l : T ⟶ U) [HasPullback p o]
    [PreservesLimit (cospan p o) F] (h : i ≫ p = l ≫ o)
    (ker : IsPullback (F.map i) (F.map l) (F.map p) (F.map o)) :
    ∃ v : F.obj (pullback p o) ⟶ F.obj T,
      F.map (pullback.lift i l h) ≫ v = 𝟙 _ ∧
      v ≫ F.map (pullback.lift i l h) = 𝟙 _ := by
  letI := actionRankBaseKernel F p i o l h ker
  exact ⟨inv (F.map (pullback.lift i l h)), IsIso.hom_inv_id _, IsIso.inv_hom_id _⟩

/-- At the common stage it suffices to descend two inverse equations and
the first projection. The second projection goes to the terminal object. -/
theorem descendKernelStage {S : Scheme.{0}} {X Y T : Over S}
    (π : X ⟶ Y) (incl : T ⟶ X) (o : Over.mk (𝟙 S) ⟶ Y)
    (u : T ⟶ pullback π o) (v : pullback π o ⟶ T)
    (hu : u ≫ pullback.fst π o = incl)
    (huv : u ≫ v = 𝟙 _) (hvu : v ≫ u = 𝟙 _) :
    incl ≫ π = lineBase _ ≫ o ∧
    ∀ h : incl ≫ π = lineBase _ ≫ o, IsIso (pullback.lift incl (lineBase _) h) := by
  have hs : u ≫ pullback.snd π o = lineBase _ := lineBase_unique _ _
  constructor
  · rw [← hu, Category.assoc, pullback.condition, ← Category.assoc, hs]
  · intro h
    have he : pullback.lift incl (lineBase _) h = u := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, hu]
      · rw [pullback.lift_snd, hs]
    rw [he]
    exact ⟨⟨v, huv, hvu⟩⟩

#print axioms descendKernelGeneric
#print axioms descendKernelStage
end Q484.HeightFull

