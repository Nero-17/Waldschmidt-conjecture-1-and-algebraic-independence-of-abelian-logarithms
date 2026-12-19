import Mathlib

open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal
universe u

theorem descend72NormProperN7 {R : Type u} [CommRing R] [IsLocalRing R]
    {E : Scheme.{u}} (f : E ⟶ Spec (CommRingCat.of R)) [IsProper f]
    (Z X Y : TopologicalSpace.Opens E)
    (special : ∀ x : E, f x = IsLocalRing.closedPoint R →
      x ∈ Z ∨ x ∈ X ∨ x ∈ Y) :
    ∀ x : E, x ∈ Z ∨ x ∈ X ∨ x ∈ Y := by
  intro x
  by_contra hx
  let bad : Set E := ((Z : Set E) ∪ ((X : Set E) ∪ (Y : Set E)))ᶜ
  have hc : IsClosed bad :=
    (Z.isOpen.union (X.isOpen.union Y.isOpen)).isClosed_compl
  have imageClosed : IsClosed (f '' bad) := f.isClosedMap bad hc
  have mem : f x ∈ f '' bad := ⟨x, hx, rfl⟩
  have hit : IsLocalRing.closedPoint R ∈ f '' bad :=
    (IsLocalRing.specializes_closedPoint (R := R) (f x)).mem_closed imageClosed mem
  obtain ⟨y, hy, eq⟩ := hit
  exact hy (special y eq)

#print axioms descend72NormProperN7
end Q484.Crystal
