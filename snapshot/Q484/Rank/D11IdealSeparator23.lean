import Q484.Rank.D11Milne

namespace Q484.Rank
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped Classical CategoryTheory.MonObj
local notation "Ω" => AlgebraicClosure ℚ

theorem d11_ideal_separator23 (P : AbelianVariety ℚ) (R : CommRingCat.{0})
    (u : Spec R ⟶ P.variety.left) (H : AddSubgroup (P.pointsOver Ω))
    {I : Type} (π : MvPolynomial I ℚ →+* R) (onto : Function.Surjective π)
    (J : Ideal R) (t : R ⟶ CommRingCat.of Ω)
    (inside : ∀ x ∈ H, ∀ f : R ⟶ CommRingCat.of Ω,
      Spec.map f ≫ u = x.toMul.left → ∀ a ∈ J, f a = 0)
    (outside : ¬ ∀ a ∈ J, t a = 0) :
    ∃ p : MvPolynomial I ℚ, π p ∈ J ∧
      (∀ x ∈ H, ∀ f : R ⟶ CommRingCat.of Ω,
        Spec.map f ≫ u = x.toMul.left → f (π p) = 0) ∧ t (π p) ≠ 0 := by
  push_neg at outside
  obtain ⟨a,ha,ht⟩ := outside
  obtain ⟨p,rfl⟩ := onto a
  exact ⟨p,ha,fun x hx f hf => inside x hx f hf _ ha,ht⟩

#print axioms d11_ideal_separator23
end Q484.Rank
