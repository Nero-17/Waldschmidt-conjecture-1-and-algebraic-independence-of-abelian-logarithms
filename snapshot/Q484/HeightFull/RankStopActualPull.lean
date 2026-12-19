import Q484.HeightFull.ActionRankMap
import Q484.HeightFull.ActionProduct
import Q484.HeightFull.PullGroup
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open Q484.Height
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4800

theorem rankStopActualPull {L I : Type} [Field L] [Fintype I] [LinearOrder I]
    {B V : Over (Spec (.of L))} [GrpObj B] [IsCommMonObj B] [GrpObj V] [IsCommMonObj V]
    (projection : V ⟶ B) [IsMonHom projection]
    (torus : PairIndex I → Over (Spec (.of L))) [∀ j, GrpObj (torus j)] [∀ j, IsCommMonObj (torus j)]
    (torBase : ∀ j, torus j ⟶ B) [∀ j, IsMonHom (torBase j)] :
    ∃ (G₀ : Over (Spec (.of L))) (_ : GrpObj G₀) (_ : IsCommMonObj G₀)
      (u₀ : G₀ ⟶ (∏ᶜ fun _ : I => B)) (v₀ : G₀ ⟶ (∏ᶜ torus))
      (_ : IsPullback u₀ v₀ (fibreBaseArrow I B) (fibreTupleArrow torBase))
      (_ : ∀ j, IsMonHom (u₀ ≫ Pi.π (fun _ : I => B) j)) (_ : ∀ j, IsMonHom (v₀ ≫ Pi.π torus j))
      (G : Over (Spec (.of L))) (_ : GrpObj G) (_ : IsCommMonObj G)
      (r₀ : G ⟶ G₀) (vE : G ⟶ ∏ᶜ fun _ : I => V),
      IsPullback r₀ vE u₀ (Pi.lift fun i => Pi.π (fun _ : I => V) i ≫ projection) ∧
      IsMonHom r₀ ∧ ∀ i, IsMonHom (vE ≫ Pi.π (fun _ : I => V) i) := by
  obtain ⟨G₀,u₀,v₀,sq,grp₀,comm₀,hu,hv⟩ := actionProduct_exists torBase
  obtain ⟨base,_,baseProj⟩ := actionRankPiGroup I B
  obtain ⟨vec,vecComm,vecProj⟩ := actionRankPiGroup I V
  let p : (∏ᶜ fun _ : I => V) ⟶ (∏ᶜ fun _ : I => B) :=
    Pi.lift fun i => Pi.π (fun _ : I => V) i ≫ projection
  haveI : ∀ i, IsMonHom (p ≫ Pi.π (fun _ : I => B) i) := by
    intro i
    unfold p
    rw [Pi.lift_comp_π]
    infer_instance
  haveI : IsMonHom u₀ := actionRankMap u₀
  haveI : IsMonHom p := actionRankMap p
  have joint := IsPullback.of_hasPullback u₀ p
  obtain ⟨grp,comm,hr,he⟩ := pullback_group joint
  refine ⟨G₀,grp₀,comm₀,u₀,v₀,sq,hu,hv,_,grp,comm,_,_,joint,hr,?_⟩
  intro i
  infer_instance

#print axioms rankStopActualPull
end Q484.HeightFull
