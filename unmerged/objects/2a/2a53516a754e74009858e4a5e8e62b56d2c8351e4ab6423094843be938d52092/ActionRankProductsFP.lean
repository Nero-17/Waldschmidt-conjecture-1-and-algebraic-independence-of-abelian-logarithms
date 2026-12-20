import Q484.HeightFull.ActionRankFamilyFinite
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.Obj
namespace Q484.HeightFull
open Q484.Height
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K]
theorem actionRankProductsFP (G : Over (Spec (.of K))) [QuasiCompact G.hom]
    [IsSeparated G.hom] [LocallyOfFiniteType G.hom] (J : Type) [Finite J] :
    QuasiCompact (∏ᶜ fun _ : J => G).hom ∧
    LocallyOfFinitePresentation (∏ᶜ fun _ : J => G).hom ∧
    QuasiSeparated (∏ᶜ fun _ : J => G).hom := by
  have hs : IsSeparated (∏ᶜ fun _ : J => G).hom :=
    goodLineFanProperty (@IsSeparated.{0}) (fun _ => by intros; infer_instance)
      (Pi.π (fun _ : J => G)) (limit.isLimit (Discrete.functor (fun _ : J => G)))
      (fun _ => by infer_instance)
  have ht : LocallyOfFiniteType (∏ᶜ fun _ : J => G).hom :=
    goodLineFanProperty (@LocallyOfFiniteType.{0}) (fun _ => by intros; infer_instance)
      (Pi.π (fun _ : J => G)) (limit.isLimit (Discrete.functor (fun _ : J => G)))
      (fun _ => by infer_instance)
  exact ⟨goodLineFanProperty (@QuasiCompact.{0}) (fun _ => by intros; infer_instance)
      (Pi.π (fun _ : J => G)) (limit.isLimit (Discrete.functor (fun _ : J => G)))
      (fun _ => by infer_instance), inferInstance, inferInstance⟩
#print axioms actionRankProductsFP
end Q484.HeightFull
