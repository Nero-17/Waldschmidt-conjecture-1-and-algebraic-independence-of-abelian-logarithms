import Q484.HeightFull.ActionRankBaseKernel
import Q484.HeightFull.DescendIsoTail
import Q484.HeightFull.LineKernel

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
namespace Q484.HeightFull
open Q484.Height
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private theorem mappedKernelSquare {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {X Y T U : C} (p : X ⟶ Y) (i : T ⟶ X)
    (o : U ⟶ Y) (l : T ⟶ U) [HasPullback p o]
    [PreservesLimit (cospan p o) F] (h : i ≫ p = l ≫ o)
    [IsIso (F.map (pullback.lift i l h))] :
    IsPullback (F.map i) (F.map l) (F.map p) (F.map o) := by
  refine ((IsPullback.of_hasPullback p o).map F).of_iso
    (asIso (F.map (pullback.lift i l h))).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ (by simp) (by simp)
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.eq_inv_comp]
    rw [asIso_hom, ← F.map_comp, pullback.lift_fst]
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.eq_inv_comp]
    rw [asIso_hom, ← F.map_comp, pullback.lift_snd]

theorem descendKernelTransport {K : Type} [Field K] [NumberField K] (i : actionRankIndex K)
    {X Y T : Over (Spec (.of (actionRankRing i)))}
    (π : X ⟶ Y) (incl : T ⟶ X) (o : Over.mk (𝟙 _) ⟶ Y)
    (h : incl ≫ π = lineBase T ≫ o)
    [Flat T.hom] [IsSeparated T.hom] [LocallyOfFinitePresentation T.hom]
    [Flat (pullback π o).hom] [IsSeparated (pullback π o).hom]
    [CompactSpace (pullback π o).left] [QuasiSeparatedSpace (pullback π o).left]
    (ker : let F := Over.pullback (descendTailBase i)
           IsPullback (F.map incl) (F.map (lineBase T)) (F.map π) (F.map o)) :
    ∀ᶠ j in atTop, let F := Over.pullback (descendNext i j)
      IsPullback (F.map incl) (F.map (lineBase T)) (F.map π) (F.map o) := by
  haveI := actionRankBaseKernel (Over.pullback (descendTailBase i)) π incl o (lineBase T) h ker
  refine (descendIsoTail i (pullback.lift incl (lineBase T) h)).mono ?_
  intro j hj
  letI := hj
  exact mappedKernelSquare (Over.pullback (descendNext i j)) π incl o (lineBase T) h

#print axioms descendKernelTransport
end Q484.HeightFull
