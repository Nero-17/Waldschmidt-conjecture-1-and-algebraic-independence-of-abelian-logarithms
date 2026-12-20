import Q484.HeightFull.DescendOverArrow
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
namespace Q484.HeightFull
open Q484.Height
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {K : Type} [Field K] [NumberField K] (i : actionRankIndex K)

abbrev descendNext (j : actionRankIndex K) :=
  Spec.map (CommRingCat.ofHom (actionRankTransition (show i ≤ i ⊔ j from le_sup_left)))

theorem descendNextComm (j : actionRankIndex K) :
    descendTailBase (i ⊔ j) ≫ descendNext i j = descendTailBase i :=
  descendTailCompatible i (.op j)

def descendOverAt {X Y : Over (Spec (.of (actionRankRing i)))}
    (a : (Over.pullback (descendTailBase i)).obj X ⟶ (Over.pullback (descendTailBase i)).obj Y)
    (j : actionRankIndex K) : Prop :=
  ∃ d : (Over.pullback (descendNext i j)).obj X ⟶ (Over.pullback (descendNext i j)).obj Y,
    (Over.pullback (descendTailBase (i ⊔ j))).map d ≫
      (goodOpenIso Y _ _ _ (descendNextComm i j)).hom =
      (goodOpenIso X _ _ _ (descendNextComm i j)).hom ≫ a

theorem descendOverTail {X Y : Over (Spec (.of (actionRankRing i)))}
    [CompactSpace X.left] [QuasiSeparatedSpace X.left] [LocallyOfFinitePresentation Y.hom]
    (a : (Over.pullback (descendTailBase i)).obj X ⟶ (Over.pullback (descendTailBase i)).obj Y) :
    ∀ᶠ j in atTop, descendOverAt i a j := by
  run_tac do dbg_trace "LP_TACTIC 30"
  letI := descendTailAffine i
  run_tac do dbg_trace "LP_TACTIC 31"
  have hf := descendFiniteArrows (descendTailDiagram i) (descendTailStructure i)
    (descendTailCone i) (descendTailLimit i) (descendTailBase i) (descendTailCompatible i)
    (X := fun _ : Unit => X.left) (Y := fun _ => Y.left)
    (fun _ => X.hom) (fun _ => Y.hom) (fun _ => descendOverRaw a)
    (fun _ => descendOverRawBase a)
  run_tac do dbg_trace "LP_TACTIC 36"
  refine hf.mono ?_
  run_tac do dbg_trace "LP_TACTIC 37"
  intro j hj
  run_tac do dbg_trace "LP_TACTIC 38"
  obtain ⟨g,hw,he⟩ := hj ()
  run_tac do dbg_trace "LP_TACTIC 39"
  exact descendOverArrow (X := X) (Y := Y) (descendNextComm i j) a g hw he

#print axioms descendOverTail
end
end Q484.HeightFull

