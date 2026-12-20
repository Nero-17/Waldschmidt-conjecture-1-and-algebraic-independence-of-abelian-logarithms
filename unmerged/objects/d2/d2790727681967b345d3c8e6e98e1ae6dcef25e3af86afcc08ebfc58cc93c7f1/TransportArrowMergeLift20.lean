import Q484.Crystal.CechLocal

namespace Q484.Crystal
universe u

theorem arrowMergeLift20 {A B T : Type u} [CommRing A] [CommRing B] [CommRing T]
    [Algebra A B] [Algebra A T] (l : B →ₐ[A] T) (c : A)
    (B₀ T₀ : Type u) [CommRing B₀] [CommRing T₀] [Algebra B B₀] [Algebra T T₀]
    [IsLocalization.Away (algebraMap A B c) B₀]
    [IsLocalization.Away (algebraMap A T c) T₀] :
    ∃ p : B₀ →+* T₀, ∀ x, algebraMap T T₀ (l x) = p (algebraMap B B₀ x) := by
  have hu : IsUnit (((algebraMap T T₀).comp l.toRingHom) (algebraMap A B c)) := by
    change IsUnit (algebraMap T T₀ (l (algebraMap A B c)))
    rw [l.commutes]
    exact IsLocalization.Away.algebraMap_isUnit _
  refine ⟨IsLocalization.Away.lift (algebraMap A B c) hu, fun x => ?_⟩
  exact (IsLocalization.Away.lift_eq (S := B₀) (algebraMap A B c) hu x).symm

#print axioms arrowMergeLift20
end Q484.Crystal
