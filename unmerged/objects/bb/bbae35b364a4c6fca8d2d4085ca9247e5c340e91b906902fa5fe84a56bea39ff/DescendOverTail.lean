import Q484.HeightFull.DescendOverArrow
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
namespace Q484.HeightFull
open Q484.Height
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 80000
variable {K : Type} [Field K] [NumberField K] (i : actionRankIndex K)

abbrev descendNext (j : actionRankIndex K) :=
  Spec.map (CommRingCat.ofHom (actionRankTransition (show i ≤ i ⊔ j from le_sup_left)))

theorem descendNextComm (j : actionRankIndex K) :
    descendTailBase (i ⊔ j) ≫ descendNext i j = descendTailBase i :=
  descendTailCompatible i (.op j)

def descendSystemAt {I : Type} [Preorder I] {S : Scheme.{0}}
    (D : Iᵒᵖ ⥤ Scheme.{0}) (t : D ⟶ (Functor.const Iᵒᵖ).obj S)
    (c : Cone D) (b : c.pt ⟶ S) (hb : ∀ i, c.π.app i ≫ t.app i = b)
    {X Y : Over S} (a : (Over.pullback b).obj X ⟶ (Over.pullback b).obj Y) (j : I) : Prop :=
  ∃ d : (Over.pullback (t.app (.op j))).obj X ⟶ (Over.pullback (t.app (.op j))).obj Y,
    (Over.pullback (c.π.app (.op j))).map d ≫ (goodOpenIso Y _ _ _ (hb (.op j))).hom =
      (goodOpenIso X _ _ _ (hb (.op j))).hom ≫ a

abbrev descendOverAt {X Y : Over (Spec (.of (actionRankRing i)))}
    (a : (Over.pullback (descendTailBase i)).obj X ⟶ (Over.pullback (descendTailBase i)).obj Y)
    (j : actionRankIndex K) : Prop :=
  descendSystemAt (descendTailDiagram i) (descendTailStructure i) (descendTailCone i)
    (descendTailBase i) (descendTailCompatible i) (X := X) (Y := Y) a j

theorem descendOverSystem {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    [IsCofiltered Iᵒᵖ] {S : Scheme.{0}} [IsAffine S]
    (D : Iᵒᵖ ⥤ Scheme.{0}) [∀ i, IsAffine (D.obj i)]
    (t : D ⟶ (Functor.const Iᵒᵖ).obj S)
    (c : Cone D) (hc : IsLimit c) (b : c.pt ⟶ S)
    (hb : ∀ i, c.π.app i ≫ t.app i = b)
    {X Y : Over S} [CompactSpace X.left] [QuasiSeparatedSpace X.left]
    [LocallyOfFinitePresentation Y.hom]
    (a : (Over.pullback b).obj X ⟶ (Over.pullback b).obj Y) :
    ∀ᶠ j : I in atTop, descendSystemAt D t c b hb (X := X) (Y := Y) a j := by
  have hf := descendFiniteArrows D t c hc b hb
    (X := fun _ : Unit => X.left) (Y := fun _ => Y.left)
    (fun _ => X.hom) (fun _ => Y.hom) (fun _ => descendOverRaw a)
    (fun _ => descendOverRawBase a)
  refine hf.mono ?_
  intro j hj
  obtain ⟨g,hw,he⟩ := hj ()
  exact descendOverArrow (X := X) (Y := Y) (hb (.op j)) a g hw he

theorem descendOverTail {X Y : Over (Spec (.of (actionRankRing i)))}
    [CompactSpace X.left] [QuasiSeparatedSpace X.left] [LocallyOfFinitePresentation Y.hom]
    (a : (Over.pullback (descendTailBase i)).obj X ⟶ (Over.pullback (descendTailBase i)).obj Y) :
    ∀ᶠ j in atTop, descendOverAt i a j := by
  letI := descendTailAffine i
  exact descendOverSystem (I := actionRankIndex K) (S := Spec (.of (actionRankRing i))) (descendTailDiagram i) (descendTailStructure i)
    (descendTailCone i) (descendTailLimit i) (descendTailBase i) (descendTailCompatible i)
    (X := X) (Y := Y) a

#print axioms descendOverTail
end
end Q484.HeightFull



