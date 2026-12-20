import Q484.CrystalFull.TransportRefine

namespace Q484.Crystal
universe u
variable {R B C T : Type u} [CommRing R] [CommRing B] [CommRing C] [CommRing T]
    [Algebra R B] [Algebra R C] [Algebra R T] [Algebra B T] [Algebra C T]
    [IsScalarTower R B T] [IsScalarTower R C T]
set_option maxHeartbeats 1600000

theorem transport_change_localization (a b : C) [IsLocalization.Away a T] :
    let V := Localization.Away b
    let S := Localization.Away (algebraMap C T b)
    ∃ h : Algebra V S, letI := h
      IsScalarTower R V S ∧ IsScalarTower C V S ∧
      IsLocalization.Away (algebraMap C V a) S ∧ IsLocalization.Away (a*b) S := by
  intro V S
  have hu : IsUnit (algebraMap C S b) := by
    rw [IsScalarTower.algebraMap_apply C T S]
    exact IsLocalization.Away.algebraMap_isUnit _
  let i : V →ₐ[C] S := IsLocalization.Away.liftAlgHom b
    (f := IsScalarTower.toAlgHom C C S) (by exact hu)
  letI : Algebra V S := i.toRingHom.toAlgebra
  letI : IsScalarTower C V S := IsScalarTower.of_algebraMap_eq (fun x => (i.commutes x).symm)
  have hr : IsScalarTower R V S := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rw [IsScalarTower.algebraMap_apply R C S,IsScalarTower.algebraMap_apply R C V,
      ← IsScalarTower.algebraMap_apply C V S]
  exact ⟨inferInstance,hr,inferInstance,IsLocalization.Away.commutes V T S b a,
    IsLocalization.Away.mul' T S a b⟩

end Q484.Crystal

