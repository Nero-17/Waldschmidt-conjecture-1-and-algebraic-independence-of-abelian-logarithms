import Q484.CrystalFull.Descend72NormProperN7

open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal
universe u

theorem descend72NormClosed23 {R : Type u} [CommRing R] [IsLocalRing R]
    {E : Scheme.{u}} (f : E ⟶ Spec (CommRingCat.of R)) [IsProper f]
    (Z X Y : TopologicalSpace.Opens E)
    (special : ∀ x : E, f x = IsLocalRing.closedPoint R →
      IsClosed ({x} : Set E) → x ∈ Z ∨ x ∈ X ∨ x ∈ Y) :
    ∀ x : E, x ∈ Z ∨ x ∈ X ∨ x ∈ Y := by
  letI : CompactSpace E := QuasiCompact.compactSpace_of_compactSpace f
  intro x
  by_contra hx
  let bad : Set E := ((Z : Set E) ∪ ((X : Set E) ∪ (Y : Set E)))ᶜ
  have hc : IsClosed bad :=
    (Z.isOpen.union (X.isOpen.union Y.isOpen)).isClosed_compl
  obtain ⟨y, hy, hclosed⟩ := hc.exists_closed_singleton ⟨x, hx⟩
  have hit : IsLocalRing.closedPoint R ∈ f '' ({y} : Set E) :=
    (IsLocalRing.specializes_closedPoint (R := R) (f y)).mem_closed
      (f.isClosedMap _ hclosed) ⟨y, rfl, rfl⟩
  obtain ⟨z, hz, eq⟩ := hit
  have hzy : z = y := hz
  subst z
  exact hy (special y eq hclosed)

#print axioms descend72NormClosed23
end Q484.Crystal
