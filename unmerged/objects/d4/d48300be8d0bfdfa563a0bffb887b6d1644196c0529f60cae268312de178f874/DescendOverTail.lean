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

theorem descendOverSystem {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    [IsCofiltered Iᵒᵖ] {S : Scheme.{0}} [IsAffine S]
    (D : Iᵒᵖ ⥤ Scheme.{0}) [∀ i, IsAffine (D.obj i)]
    (t : D ⟶ (Functor.const Iᵒᵖ).obj S)
    (c : Cone D) (hc : IsLimit c) (b : c.pt ⟶ S)
    (hb : ∀ i, c.π.app i ≫ t.app i = b)
    {X Y : Over S} [CompactSpace X.left] [QuasiSeparatedSpace X.left]
    [LocallyOfFinitePresentation Y.hom]
    (a : (Over.pullback b).obj X ⟶ (Over.pullback b).obj Y) :
    ∀ᶠ j : I in atTop,
      ∃ d : (Over.pullback (t.app (.op j))).obj X ⟶ (Over.pullback (t.app (.op j))).obj Y,
        (Over.pullback (c.π.app (.op j))).map d ≫ (goodOpenIso Y _ _ _ (hb (.op j))).hom =
          (goodOpenIso X _ _ _ (hb (.op j))).hom ≫ a := by
  run_tac do dbg_trace "LP_TACTIC 39"
  have hf := descendFiniteArrows D t c hc b hb
    (X := fun _ : Unit => X.left) (Y := fun _ => Y.left)
    (fun _ => X.hom) (fun _ => Y.hom) (fun _ => descendOverRaw a)
    (fun _ => descendOverRawBase a)
  run_tac do dbg_trace "LP_TACTIC 43"
  refine hf.mono ?_
  run_tac do dbg_trace "LP_TACTIC 44"
  intro j hj
  run_tac do dbg_trace "LP_TACTIC 45"
  obtain ⟨g,hw,he⟩ := hj ()
  run_tac do dbg_trace "LP_TACTIC 46"
  exact descendOverArrow (X := X) (Y := Y) (hb (.op j)) a g hw he

theorem descendOverTail {X Y : Over (Spec (.of (actionRankRing i)))}
    [CompactSpace X.left] [QuasiSeparatedSpace X.left] [LocallyOfFinitePresentation Y.hom]
    (a : (Over.pullback (descendTailBase i)).obj X ⟶ (Over.pullback (descendTailBase i)).obj Y) :
    ∀ᶠ j in atTop, descendOverAt i a j := by
  run_tac do dbg_trace "LP_TACTIC 52"
  letI := descendTailAffine i
  run_tac do dbg_trace "LP_TACTIC 53"
  exact descendOverSystem (descendTailDiagram i) (descendTailStructure i)
    (descendTailCone i) (descendTailLimit i) (descendTailBase i) (descendTailCompatible i)
    (X := X) (Y := Y) a

#print axioms descendOverTail
end
end Q484.HeightFull
