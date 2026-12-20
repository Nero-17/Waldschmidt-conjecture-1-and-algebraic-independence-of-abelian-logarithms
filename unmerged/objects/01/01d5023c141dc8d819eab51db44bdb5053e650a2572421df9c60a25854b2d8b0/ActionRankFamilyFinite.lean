import Q484.HeightFull.ActionProductFinite
import Q484.HeightFull.GoodLineChart

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.Obj
namespace Q484.HeightFull
open Q484.Height
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

variable {K I : Type} [Field K] [LinearOrder I] [Fintype I]
    {G B : Over (Spec (.of K))} [QuasiCompact B.hom] [IsSeparated B.hom]
    [LocallyOfFiniteType B.hom] {S : PairIndex I → Over (Spec (.of K))}

theorem actionRankFamilyFinite (f : ∀ j, S j ⟶ B)
    (arrow : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback arrow v (fibreBaseArrow I B) (fibreTupleArrow f))
    (hc : ∀ j, QuasiCompact (f j).left) (hs : ∀ j, IsSeparated (f j).left)
    (ht : ∀ j, LocallyOfFiniteType (f j).left) :
    QuasiCompact G.hom ∧ IsSeparated G.hom ∧ LocallyOfFiniteType G.hom := by
  have sep (J : Type) [Finite J] : IsSeparated (∏ᶜ fun _ : J => B).hom :=
    goodLineFanProperty (@IsSeparated.{0}) (fun _ => by intros; infer_instance)
      (Pi.π (fun _ : J => B)) (limit.isLimit (Discrete.functor (fun _ : J => B)))
      (fun _ => by infer_instance)
  have sepI := sep I
  have sepPair := sep (PairIndex I)
  have compI : QuasiCompact (∏ᶜ fun _ : I => B).hom :=
    goodLineFanProperty (@QuasiCompact.{0}) (fun _ => by intros; infer_instance)
      (Pi.π (fun _ : I => B)) (limit.isLimit (Discrete.functor (fun _ : I => B)))
      (fun _ => by infer_instance)
  have compS : QuasiCompact ((fibreTupleArrow f).left ≫ (∏ᶜ fun _ : PairIndex I => B).hom) := by
    rw [Over.w]
    apply goodLineFanProperty (@QuasiCompact.{0}) (fun _ => by intros; infer_instance)
      (Pi.π S) (limit.isLimit (Discrete.functor S))
    intro j
    rw [← Over.w (f j)]
    have := hc j
    infer_instance
  have sepS : IsSeparated ((fibreTupleArrow f).left ≫ (∏ᶜ fun _ : PairIndex I => B).hom) := by
    rw [Over.w]
    apply goodLineFanProperty (@IsSeparated.{0}) (fun _ => by intros; infer_instance)
      (Pi.π S) (limit.isLimit (Discrete.functor S))
    intro j
    rw [← Over.w (f j)]
    have := hs j
    infer_instance
  have compArrow : QuasiCompact arrow.left :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) (sq.map (Over.forget _)).flip
      (QuasiCompact.of_comp (fibreTupleArrow f).left (∏ᶜ fun _ : PairIndex I => B).hom)
  have sepArrow : IsSeparated arrow.left :=
    MorphismProperty.of_isPullback (P := @IsSeparated) (sq.map (Over.forget _)).flip
      (IsSeparated.of_comp (f := (fibreTupleArrow f).left) (g := (∏ᶜ fun _ : PairIndex I => B).hom))
  refine ⟨?_,?_,actionProduct_locallyOfFiniteType f arrow v sq ht⟩ <;>
    rw [← Over.w arrow] <;> infer_instance

#print axioms actionRankFamilyFinite
end Q484.HeightFull
