import Q484.Spread.Morphism
import Q484.HeightFull.ActionRankLimitSystem
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
namespace Q484.HeightFull
open Q484.Spread
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem descendFiniteArrows {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    [IsCofiltered Iᵒᵖ] {S : Scheme.{0}} [IsAffine S]
    (D : Iᵒᵖ ⥤ Scheme.{0}) [∀ i, IsAffine (D.obj i)]
    (t : D ⟶ (Functor.const Iᵒᵖ).obj S)
    (c : Cone D) (hc : IsLimit c) (b : c.pt ⟶ S)
    (hb : ∀ i, c.π.app i ≫ t.app i = b)
    {J : Type} [Finite J] {X Y : J → Scheme.{0}}
    [∀ r, CompactSpace (X r)] [∀ r, QuasiSeparatedSpace (X r)]
    (x : ∀ r, X r ⟶ S) (y : ∀ r, Y r ⟶ S)
    [∀ r, LocallyOfFinitePresentation (y r)]
    (a : ∀ r, pullback b (x r) ⟶ pullback b (y r))
    (ha : ∀ r, a r ≫ pullback.fst b (y r) = pullback.fst b (x r)) :
    ∀ᶠ i : I in atTop, ∀ r, ∃ g : pullback (t.app (.op i)) (x r) ⟶ Y r,
      g ≫ y r = pullback.snd _ (x r) ≫ x r ∧
      baseProjection (c.π.app (.op i)) (x r) (hb (.op i)) ≫ g =
        a r ≫ pullback.snd b (y r) := by
  apply eventually_all.mpr
  intro r
  obtain ⟨j,g,hg,he⟩ := descendMorphism D t c hc b hb (x r) (y r) (a r) (ha r)
  filter_upwards [eventually_ge_atTop j.unop] with i hi
  let f : Opposite.op i ⟶ j := (homOfLE hi).op
  have h : D.map f ≫ t.app j = t.app (.op i) := by simpa using t.naturality f
  let p := baseProjection (D.map f) (x r) h
  have hp : baseProjection (c.π.app (.op i)) (x r) (hb (.op i)) ≫ p =
      baseProjection (c.π.app j) (x r) (hb j) := by
    apply pullback.hom_ext <;>
      simp only [p,baseProjection,Category.assoc,pullback.lift_fst,
        pullback.lift_fst_assoc,pullback.lift_snd,c.w f]
  refine ⟨p ≫ g ≫ pullback.snd _ (y r),?_,?_⟩
  · rw [Category.assoc,Category.assoc,← pullback.condition,← Category.assoc g,hg,
      pullback.condition,← Category.assoc]
    exact congrArg (fun q => q ≫ x r) (pullback.lift_snd _ _ _)
  · rw [← Category.assoc,hp,← Category.assoc,he,Category.assoc]
    simp only [baseProjection,pullback.lift_snd]

#print axioms descendFiniteArrows
end Q484.HeightFull
