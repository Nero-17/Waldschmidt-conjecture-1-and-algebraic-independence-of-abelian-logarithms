import Mathlib.AlgebraicGeometry.Morphisms.Separated

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Q484.AddChange

universe u
variable {X P S T : Scheme.{u}}

theorem closedPairOver {p : P ⟶ S} [IsSeparated p]
    (e f : X ⟶ P) [IsClosedImmersion e] (w : e ≫ p = f ≫ p) :
    IsClosedImmersion (pullback.lift e f w) := by
  haveI : IsClosedImmersion (pullback.lift e f w ≫ pullback.fst p p) := by
    rw [pullback.lift_fst]
    infer_instance
  exact IsClosedImmersion.of_comp _ (pullback.fst p p)

theorem closedSymmetricPair (p : P ⟶ S) [IsSeparated p]
    (e : X ⟶ P) [IsClosedImmersion e] (i : X ⟶ X)
    (over : i ≫ e ≫ p = e ≫ p) (inv : i ≫ i = 𝟙 X)
    (s : pullback p p ⟶ T) [IsClosedImmersion s] :
    ∃ g : X ⟶ pullback p p, IsClosedImmersion (g ≫ s) ∧
      g ≫ pullback.fst p p = e ∧ g ≫ pullback.snd p p = i ≫ e ∧
      i ≫ g = g ≫ pullback.lift (pullback.snd p p) (pullback.fst p p)
        (pullback.condition (f := p) (g := p)).symm := by
  have w : e ≫ p = (i ≫ e) ≫ p := by rw [Category.assoc, over]
  haveI := closedPairOver e (i ≫ e) w
  refine ⟨pullback.lift e (i ≫ e) w, inferInstance, pullback.lift_fst ..,
    pullback.lift_snd .., ?_⟩
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_snd, pullback.lift_fst]
  · simp only [Category.assoc, pullback.lift_snd, pullback.lift_fst]
    rw [← Category.assoc, inv, Category.id_comp]

end Q484.AddChange
