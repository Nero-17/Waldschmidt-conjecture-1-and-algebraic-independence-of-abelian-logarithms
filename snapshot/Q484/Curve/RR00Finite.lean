import Q484.Curve.StollProductFormula

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Module
open scoped WithZero
theorem rr00Finite {k : Type} [Field k] [IsAlgClosed k]
    (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
    [Algebra k C.left.functionField]
    [∀ x : (fieldSource k ⟶ C), IsDiscreteValuationRing (stollStalk C x)]
    [∀ x : (fieldSource k ⟶ C), Algebra k (stollStalk C x)]
    [∀ x : (fieldSource k ⟶ C), IsScalarTower k (stollStalk C x) C.left.functionField]
    (π : ∀ x : (fieldSource k ⟶ C), stollStalk C x) (irr : ∀ x, Irreducible (π x))
    (o : fieldSource k ⟶ C) (g : ℤ)
    (rr : ∀ E : (fieldSource k ⟶ C) →₀ ℤ, (∀ x, 0 ≤ E x) →
      stollDegree E + 1 - g ≤ (finrank k (stollSections C π irr E) : ℤ))
    (d : (fieldSource k ⟶ C) →₀ ℤ) : Module.Finite k (stollSections C π irr d) := by
  classical
  let D := d.mapRange (fun n : ℤ => max n 0) (by simp)
  let m := max (g - stollDegree D) 0
  let E := D + Finsupp.single o m
  have hm (x : fieldSource k ⟶ C) : 0 ≤ (Finsupp.single o m : _ →₀ ℤ) x := by
    rw [Finsupp.single_apply]
    split
    · exact le_max_right _ _
    · exact le_rfl
  have hD (x : fieldSource k ⟶ C) : max (d x) 0 ≤ E x := by
    unfold E D
    rw [Finsupp.add_apply, Finsupp.mapRange_apply]
    exact le_add_of_nonneg_right (hm x)
  have hp := rr E (fun x => (le_max_right _ _).trans (hD x))
  have he : stollDegree E = stollDegree D + m := by
    unfold E
    rw [map_add]
    congr 1
    change (Finsupp.single o m).sum (fun _ n => n) = m
    simp
  have pos : 0 < finrank k (stollSections C π irr E) := by
    have h : g - stollDegree D ≤ m := le_max_left _ _
    omega
  letI := Module.finite_of_finrank_pos pos
  have sub : stollSections C π irr d ≤ stollSections C π irr E := by
    intro a ha x
    exact (ha x).trans (WithZero.exp_le_exp.mpr ((le_max_left _ _).trans (hD x)))
  exact Module.Finite.of_injective (Submodule.inclusion sub) (Submodule.inclusion_injective sub)

#print axioms rr00Finite
end Q484.Curve
