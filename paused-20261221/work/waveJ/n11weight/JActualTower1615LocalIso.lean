import JActualTower1549LocalImage
namespace Q484.Curve
noncomputable section
open scoped Classical
open Module WeierstrassCurve.Affine
local notation "G" => WeierstrassCurve.Affine.Point (descentCurve DescentField)
local notation "B" => WeierstrassCurve.Affine.Point (descentCurve ℚ)
local notation "L" => WeierstrassCurve.Affine.Point (descentCurve DescentCompletion)
local notation "C" => WeierstrassCurve.Affine.Point (descentCurve ℚ_[2])

private theorem tower1635ImageIso {F U V W : Type*} [Field F]
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (loc : U →ₗ[F] V) (k : V →ₗ[F] W)
    (hr : finrank F (LinearMap.range loc) = 2)
    (hk : finrank F (LinearMap.range (k.comp loc)) = 2) :
    ∃ e : LinearMap.range loc ≃ₗ[F] LinearMap.range (k.comp loc),
      ∀ x : LinearMap.range loc, (e x).val = k x.val := by
  letI : FiniteDimensional F (LinearMap.range loc) :=
    FiniteDimensional.of_finrank_pos (by rw [hr]; decide)
  letI : FiniteDimensional F (LinearMap.range (k.comp loc)) :=
    FiniteDimensional.of_finrank_pos (by rw [hk]; decide)
  let f : LinearMap.range loc →ₗ[F] LinearMap.range (k.comp loc) :=
    (k.domRestrict (LinearMap.range loc)).codRestrict (LinearMap.range (k.comp loc)) (by
      intro x
      obtain ⟨u,hu⟩ := x.property
      exact ⟨u,congrArg k hu⟩)
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨z,hz⟩ := y.property
    exact ⟨⟨loc z,⟨z,rfl⟩⟩,Subtype.ext hz⟩
  have hj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := f) (hr.trans hk.symm)).mpr hs
  exact ⟨LinearEquiv.ofBijective f ⟨hj,hs⟩,fun _ => rfl⟩

set_option maxHeartbeats 700000 in
theorem tower1615LocalIso
    [DecidableEq DescentField] [DecidableEq DescentCompletion] [DecidableEq ℚ_[2]]
    [Module.Finite ℤ G] [Module.Finite ℤ B]
    (l : (Fin 5 → ℤ_[2]) →+ L) (il : Function.Injective l)
    (fl : traceIndexFinite (X := Fin 5 → ℤ_[2]) (Y := L) l)
    (c : (Fin 1 → ℤ_[2]) →+ C) (ic : Function.Injective c)
    (fc : traceIndexFinite (X := Fin 1 → ℤ_[2]) (Y := C) c) :
    let loc := (onModTwo (descentPointMap (algebraMap DescentField DescentCompletion))).comp
      (LinearMap.ker (onModTwo globalPointTrace)).subtype
    ∃ e : LinearMap.range loc ≃ₗ[ZMod 2]
        LinearMap.range ((kummerFirstModTwo DescentCompletion).comp loc),
      ∀ x : LinearMap.range loc, (e x).val = kummerFirstModTwo DescentCompletion x.val := by
  intro loc
  obtain ⟨_,hr,hk⟩ := tower1549LocalImage l il fl c ic fc
  exact tower1635ImageIso loc (kummerFirstModTwo DescentCompletion) hr hk

#print axioms tower1615LocalIso
end
end Q484.Curve
