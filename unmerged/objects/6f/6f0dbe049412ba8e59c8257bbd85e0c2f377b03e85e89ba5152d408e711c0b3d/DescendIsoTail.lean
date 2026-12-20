import Q484.HeightFull.DescendIsoAt
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
namespace Q484.HeightFull
open Q484.Height
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 100000

theorem descendIsoTail {K : Type} [Field K] [NumberField K] (i : actionRankIndex K)
    {X Y : Over (Spec (.of (actionRankRing i)))}
    [Flat X.hom] [IsSeparated X.hom] [Flat Y.hom] [IsSeparated Y.hom]
    [CompactSpace Y.left] [QuasiSeparatedSpace Y.left] [LocallyOfFinitePresentation X.hom]
    (f : X ⟶ Y) [IsIso ((Over.pullback (descendTailBase i)).map f)] :
    ∀ᶠ j in atTop, IsIso ((Over.pullback (descendNext i j)).map f) := by
  run_tac do dbg_trace "LP_TACTIC 15"
  have ht := descendOverTail i (X := Y) (Y := X) (inv ((Over.pullback (descendTailBase i)).map f))
  run_tac do dbg_trace "LP_TACTIC 16"
  refine ht.mono ?_
  run_tac do dbg_trace "LP_TACTIC 17"
  intro j hj
  run_tac do dbg_trace "LP_TACTIC 18"
  obtain ⟨d,hd⟩ := hj
  run_tac do dbg_trace "LP_TACTIC 19"
  exact descendIsoAt (i ⊔ j) (S := Spec (.of (actionRankRing i)))
    (b := descendTailBase i) (t := descendNext i j) (X := X) (Y := Y)
    (descendNextComm i j) f d hd

#print axioms descendIsoTail
end Q484.HeightFull

