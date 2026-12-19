import Q484.Crystal.ExceptionNeroSpecialN7ProjectivePick23
import Q484.Crystal.ExceptionNeroSpecialN7PointExt
open CategoryTheory MonoidalCategory AlgebraicGeometry WeierstrassCurve
namespace Q484.Crystal.NeroFirstCopy
variable {L : Type} [Field L] [IsAlgClosed L] [DecidableEq L] [Infinite L]
local notation "U" => 𝟙_ (Over (Spec (CommRingCat.of L)))
set_option maxHeartbeats 3000000

theorem specialN7OverPick23 [CharP L 3] {α : Type}
    (spec : α → WeierstrassCurve L) [∀ i, (spec i).IsElliptic]
    (D : WeierstrassCurve L) [D.IsElliptic] (hd : D = ⟨0,0,0,-1,0⟩)
    (ss : ∀ i (P : (spec i).toAffine.Point), (3 : ℕ) • P = 0 → P = 0)
    (i : α) {X Y : Over (Spec (.of L))}
    [LocallyOfFiniteType X.hom] [AlgebraicGeometry.IsReduced X.left] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [AlgebraicGeometry.IsReduced Y.left] [IsSeparated Y.hom]
    (x : (U ⟶ X) ≃ (spec i).toAffine.Point) (y : (U ⟶ Y) ≃ D.toAffine.Point)
    (arrows : ∀ (v : VariableChange L) (h : v • spec i = D),
      ∃ (f : X ⟶ Y) (g : Y ⟶ X),
        (∀ P, y (P ≫ f) = traceChangeTo (spec i) v D h (x P)) ∧
        (∀ Q, traceChangeTo (spec i) v D h (x (Q ≫ g)) = y Q)) :
    ∃ n : X ≅ Y, ∀ P, y (P ≫ n.hom) = specialN7Pick spec D hd ss i (x P) := by
  obtain ⟨v, h, read, _⟩ := specialN7ProjectivePick23 spec D hd ss
  obtain ⟨f, g, hf, hg⟩ := arrows (v i) (h i)
  have front (P : U ⟶ X) : y (P ≫ f) = specialN7Pick spec D hd ss i (x P) := by
    have e := hf P
    rw [← read i] at e
    exact e
  have back (Q : U ⟶ Y) : specialN7Pick spec D hd ss i (x (Q ≫ g)) = y Q := by
    have e := hg Q
    rw [← read i] at e
    exact e
  have fg : f ≫ g = 𝟙 X := by
    apply specialN7PointExt
    intro P
    rw [← Category.assoc, Category.comp_id]
    exact x.injective ((specialN7Pick spec D hd ss i).injective
      ((back (P ≫ f)).trans (front P)))
  have gf : g ≫ f = 𝟙 Y := by
    apply specialN7PointExt
    intro Q
    rw [← Category.assoc, Category.comp_id]
    exact y.injective ((front (Q ≫ g)).trans (back Q))
  exact ⟨⟨f,g,fg,gf⟩, front⟩

#print axioms specialN7OverPick23
end Q484.Crystal.NeroFirstCopy
