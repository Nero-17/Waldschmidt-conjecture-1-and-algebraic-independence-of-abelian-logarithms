import Q484.Unnumbered.TranslateConstantGlueN6

open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal

universe u v

noncomputable def exceptionNeroOpenPoints {C : Type u} [Category.{v} C]
    {T D A : C} [One (T ⟶ A)] (j : D ⟶ A) [Mono j]
    (avoid : ∀ f : T ⟶ D, f ≫ j ≠ 1)
    (lift : ∀ g : T ⟶ A, g ≠ 1 → ∃ f : T ⟶ D, f ≫ j = g) :
    (T ⟶ D) ≃ {g : T ⟶ A // g ≠ 1} where
  toFun f := ⟨f ≫ j, avoid f⟩
  invFun g := Classical.choose (lift g.val g.property)
  left_inv f := (cancel_mono j).mp (Classical.choose_spec (lift (f ≫ j) (avoid f)))
  right_inv g := Subtype.ext (Classical.choose_spec (lift g.val g.property))

end Q484.Crystal

open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal
noncomputable def exceptionNeroOpenPointsOfRange
    {S : Scheme} {T D A : Over S} [One (T ⟶ A)]
    (t : T.left) [Subsingleton ↥T.left]
    (j : D ⟶ A) [IsOpenImmersion j.left]
    (image : ∀ g : T ⟶ A, g.left t ∈ Set.range j.left ↔ g ≠ 1) :
    (T ⟶ D) ≃ {g : T ⟶ A // g ≠ 1} := by
  letI : Mono j := ⟨by
    intro Z f g eq
    ext1
    apply (cancel_mono j.left).mp
    exact congrArg (fun h : Z ⟶ A => h.left) eq⟩
  refine exceptionNeroOpenPoints j (fun f => (image (f ≫ j)).mp ⟨f.left t, rfl⟩) ?_
  intro g hg
  have incl : Set.range g.left ⊆ Set.range j.left := by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z t]
    exact (image g).mpr hg
  let p := IsOpenImmersion.lift j.left g.left incl
  have ep : p ≫ j.left = g.left := IsOpenImmersion.lift_fac _ _ incl
  let P : T ⟶ D := Over.homMk p (by
    rw [← Over.w j, ← Category.assoc, ep, Over.w])
  exact ⟨P, by ext1; exact ep⟩

#print axioms exceptionNeroOpenPointsOfRange
end Q484.Crystal
