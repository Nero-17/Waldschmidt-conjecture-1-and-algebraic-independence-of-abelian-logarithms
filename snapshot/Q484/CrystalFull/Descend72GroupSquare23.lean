import Q484.CrystalFull.Descend72GroupN7

open CategoryTheory.Limits CategoryTheory AlgebraicGeometry
namespace Q484.CrystalFull
open Q484.Crystal

/-- Equality of the two sums may be checked locally on the test scheme.
The quotient map and both laws remain fixed throughout. -/
theorem descend72GroupSquare23 {S X T : Scheme.{0}}
    (m : X ⟶ T) (b : T ⟶ S)
    (μ : pullback (m ≫ b) (m ≫ b) ⟶ X) (ν : pullback b b ⟶ T)
    (add : ∀ (Z : Scheme.{0}) (P Q : Z ⟶ X), P ≫ m ≫ b = Q ≫ m ≫ b →
      ∃ (W : Scheme.{0}) (e : W ⟶ Z), Epi e ∧
        e ≫ traceCurveAddition (m ≫ b) μ P Q ≫ m =
          e ≫ traceCurveAddition b ν (P ≫ m) (Q ≫ m)) :
    μ ≫ m = traceCurveSquare (m ≫ b) b m rfl ≫ ν := by
  let a := m ≫ b
  have h : pullback.fst a a ≫ a = pullback.snd a a ≫ a := pullback.condition
  have ht : (pullback.fst a a ≫ m) ≫ b = (pullback.snd a a ≫ m) ≫ b := by
    rw [Category.assoc, Category.assoc]
    exact h
  obtain ⟨W,e,he,hs⟩ := add _ (pullback.fst a a) (pullback.snd a a) h
  letI : Epi e := he
  have hi : pullback.lift (pullback.fst a a) (pullback.snd a a) h =
      𝟙 (pullback a a) := by
    apply pullback.hom_ext <;> simp
  rw [trace_curve_addition_eq _ _ _ _ h, trace_curve_addition_eq _ _ _ _ ht,
    hi, Category.id_comp] at hs
  exact (cancel_epi e).mp hs

#print axioms descend72GroupSquare23
end Q484.CrystalFull
