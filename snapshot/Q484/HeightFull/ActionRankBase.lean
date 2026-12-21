import Q484.HeightFull.GoodLineModel
import Q484.Geometry.Abelian

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
open Q484.Height Q484.Geometry
set_option maxHeartbeats 1800000

theorem actionRankBase {K : Type} [Field K] (I : Type) [Finite I]
    (C : AbelianVariety K) :
    QuasiCompact (∏ᶜ fun _ : I => C.variety).hom ∧
    LocallyOfFinitePresentation (∏ᶜ fun _ : I => C.variety).hom ∧
    QuasiSeparated (∏ᶜ fun _ : I => C.variety).hom ∧
    IsSeparated (∏ᶜ fun _ : I => C.variety).hom := by
  obtain ⟨hsep,hft⟩ := goodLineFan (L := fun _ : I => C.variety)
    (Pi.π (fun _ : I => C.variety)) (limit.isLimit (Discrete.functor (fun _ : I => C.variety)))
    (fun _ => ⟨inferInstance,inferInstance⟩)
  have hcomp : QuasiCompact (∏ᶜ fun _ : I => C.variety).hom :=
    goodLineFanProperty (@QuasiCompact.{0}) (fun _ => by intros; infer_instance)
      (Pi.π (fun _ : I => C.variety)) (limit.isLimit (Discrete.functor (fun _ : I => C.variety)))
      (fun _ => by infer_instance)
  exact ⟨hcomp, LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr hft, inferInstance, hsep⟩

#print axioms actionRankBase
end Q484.HeightFull
