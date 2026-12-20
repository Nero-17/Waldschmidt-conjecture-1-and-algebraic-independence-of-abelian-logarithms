import Q484.Spread.Morphism
import Q484.HeightFull.ActionRankLimitSystem
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
namespace Q484.HeightFull
open Q484.Spread
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem descendFiniteEqual {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    [IsCofiltered Iᵒᵖ] {S : Scheme.{0}} [IsAffine S]
    (D : Iᵒᵖ ⥤ Scheme.{0}) [∀ i, IsAffine (D.obj i)]
    (t : D ⟶ (Functor.const Iᵒᵖ).obj S)
    (c : Cone D) (hc : IsLimit c) (b : c.pt ⟶ S)
    (hb : ∀ i, c.π.app i ≫ t.app i = b)
    {J : Type} [Finite J] {X Y : J → Scheme.{0}}
    [∀ r, CompactSpace (X r)] [∀ r, QuasiSeparatedSpace (X r)]
    (x : ∀ r, X r ⟶ S) (y : ∀ r, Y r ⟶ S)
    [∀ r, LocallyOfFiniteType (y r)] (i : Iᵒᵖ)
    (a a' : ∀ r, pullback (t.app i) (x r) ⟶ pullback (t.app i) (y r))
    (ha : ∀ r, a r ≫ pullback.fst _ (y r) = pullback.fst _ (x r))
    (ha' : ∀ r, a' r ≫ pullback.fst _ (y r) = pullback.fst _ (x r))
    (he : ∀ r, baseProjection (c.π.app i) (x r) (hb i) ≫ a r =
      baseProjection (c.π.app i) (x r) (hb i) ≫ a' r) :
    ∀ᶠ k : I in atTop, ∃ f : Opposite.op k ⟶ i, ∀ r,
      (modelTower D t (x r)).map f ≫ a r = (modelTower D t (x r)).map f ≫ a' r := by
  have hs : ∀ᶠ k : I in atTop, ∀ r, ∀ f : Opposite.op k ⟶ i,
      (modelTower D t (x r)).map f ≫ a r = (modelTower D t (x r)).map f ≫ a' r := by
    apply eventually_all.mpr
    intro r
    obtain ⟨j,g,hg⟩ := eventuallyEqualMorphism D t c hc b hb (x r) (y r) i
      (a r) (a' r) (ha r) (ha' r) (he r)
    filter_upwards [eventually_ge_atTop j.unop] with k hk
    intro f
    let p : Opposite.op k ⟶ j := (homOfLE hk).op
    rw [show f = p ≫ g from Subsingleton.elim _ _, Functor.map_comp, Category.assoc,
      Category.assoc, hg]
  filter_upwards [eventually_ge_atTop i.unop, hs] with k hk h
  exact ⟨(homOfLE hk).op, fun r => h r _⟩

#print axioms descendFiniteEqual
end Q484.HeightFull
