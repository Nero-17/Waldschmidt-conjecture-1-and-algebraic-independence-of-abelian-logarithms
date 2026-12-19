import Q484.HeightFull.GoodLineChart
import Q484.Geometry.Abelian

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
open Q484.Height Q484.Geometry
set_option maxHeartbeats 1800000

theorem actionRankDomain {K : Type} [Field K] (I : Type) [Finite I]
    (C : AbelianVariety K) (U : (∏ᶜ fun _ : I => C.variety).left.Opens) :
    QuasiCompact (U.ι ≫ (∏ᶜ fun _ : I => C.variety).hom) ∧
    LocallyOfFinitePresentation (U.ι ≫ (∏ᶜ fun _ : I => C.variety).hom) ∧
    QuasiSeparated (U.ι ≫ (∏ᶜ fun _ : I => C.variety).hom) := by
  have hcomp : QuasiCompact (∏ᶜ fun _ : I => C.variety).hom :=
    goodLineFanProperty (@QuasiCompact.{0}) (fun _ => by intros; infer_instance)
      (Pi.π (fun _ : I => C.variety)) (limit.isLimit (Discrete.functor (fun _ : I => C.variety)))
      (fun _ => by infer_instance)
  have hft : LocallyOfFiniteType (∏ᶜ fun _ : I => C.variety).hom :=
    goodLineFanProperty (@LocallyOfFiniteType.{0}) (fun _ => by intros; infer_instance)
      (Pi.π (fun _ : I => C.variety)) (limit.isLimit (Discrete.functor (fun _ : I => C.variety)))
      (fun _ => by infer_instance)
  have := QuasiCompact.compactSpace_of_compactSpace (∏ᶜ fun _ : I => C.variety).hom
  have := LocallyOfFiniteType.isLocallyNoetherian (∏ᶜ fun _ : I => C.variety).hom
  have : AlgebraicGeometry.IsNoetherian (∏ᶜ fun _ : I => C.variety).left := ⟨⟩
  have := LocallyOfFiniteType.isLocallyNoetherian U.ι
  have : CompactSpace U.toScheme := by
    exact isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact
      (U : Set (∏ᶜ fun _ : I => C.variety).left))
  exact ⟨inferInstance, LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance,
    inferInstance⟩

#print axioms actionRankDomain
end Q484.HeightFull
