import Q484.HeightFull.DescendSeparated
import Q484.HeightFull.DescendFlat
import Q484.HeightFull.ActionRankOpenCover

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Height
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem descendRegular {R : Type} [CommRing R] {X B T : Over (Spec (.of R))}
    [GrpObj X] [GrpObj B] [Flat B.hom] [Flat T.hom]
    [IsSeparated B.hom] [IsSeparated T.hom]
    (π : X ⟶ B) [IsMonHom π] (c : T ⟶ X) (ker : IsPullback c (lineBase _) π 1)
    {I : Type} (V : I → B.left.Opens) (cover : Surjective (Sigma.desc (fun i => (V i).ι)))
    (lift : ∀ i, (V i).toScheme ⟶ X.left) (hs : ∀ i, lift i ≫ π.left = (V i).ι) :
    IsSeparated X.hom ∧ Flat X.hom := by
  have hm : Mono c := by
    constructor
    intro U a b h
    exact ker.hom_ext h (lineBase_unique _ _)
  refine ⟨descendSeparated π c _ ker,descendFlat π c (ker.w.trans (MonObj.comp_one _))
    ?_ V ?_ lift hs⟩
  · intro U a h
    have w : a ≫ π = lineBase U ≫ (1 : Over.mk (𝟙 _) ⟶ B) := by rw [h,MonObj.comp_one]
    exact ⟨ker.lift a (lineBase U) w,ker.lift_fst _ _ w⟩
  · intro y
    obtain ⟨i,z,hz⟩ := (actionRankSigmaCover _).mp cover y
    exact ⟨i,hz ▸ z.property⟩

#print axioms descendRegular
end Q484.HeightFull
