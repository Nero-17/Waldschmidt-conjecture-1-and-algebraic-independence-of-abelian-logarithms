import Q484.Crystal.ExceptionNeroAffinePoints

open scoped TensorProduct
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 3000000

variable {L R : Type} [Field L] [CommRing R] [Algebra L R]

noncomputable def firstDeuringChordDiffN7 (L : Type) [Field L] [Algebra L R]
    (X : R) : R ⊗[L] R :=
  X ⊗ₜ[L] (1 : R) - (1 : R) ⊗ₜ[L] X

theorem firstDeuringRealChordLiftN7 (X : R)
    {B : Type} [CommRing B] [Algebra L B] [Algebra (R ⊗[L] R) B]
    [IsScalarTower L (R ⊗[L] R) B]
    [IsLocalization.Away (firstDeuringChordDiffN7 L X) B]
    (a b : R →ₐ[L] L) (hne : a X ≠ b X) :
    ∃ f : B →ₐ[L] L,
      f.comp ((IsScalarTower.toAlgHom L (R ⊗[L] R) B).comp
        (Algebra.TensorProduct.includeLeft : R →ₐ[L] R ⊗[L] R)) = a ∧
      f.comp ((IsScalarTower.toAlgHom L (R ⊗[L] R) B).comp
        (Algebra.TensorProduct.includeRight : R →ₐ[L] R ⊗[L] R)) = b := by
  let e : R ⊗[L] R →ₐ[L] L :=
    Algebra.TensorProduct.lift a b (fun _ _ => Commute.all _ _)
  have hu : IsUnit (e.toRingHom (firstDeuringChordDiffN7 L X)) := by
    apply isUnit_iff_ne_zero.mpr
    change e (firstDeuringChordDiffN7 L X) ≠ 0
    simpa only [firstDeuringChordDiffN7, map_sub, e, Algebra.TensorProduct.lift_tmul,
      map_one, mul_one, one_mul] using (sub_ne_zero.mpr hne)
  let q : B →+* L := IsLocalization.Away.lift (firstDeuringChordDiffN7 L X) hu
  have hq (z : R ⊗[L] R) : q (algebraMap (R ⊗[L] R) B z) = e z :=
    IsLocalization.Away.lift_eq (firstDeuringChordDiffN7 L X) hu z
  let f : B →ₐ[L] L := { q with
    commutes' := fun c => by
      change q (algebraMap L B c) = algebraMap L L c
      rw [IsScalarTower.algebraMap_apply L (R ⊗[L] R) B, hq]
      exact e.commutes c }
  refine ⟨f, ?_, ?_⟩
  · apply AlgHom.ext
    intro z
    change q (algebraMap (R ⊗[L] R) B (z ⊗ₜ[L] (1 : R))) = a z
    rw [hq]
    simp [e, Algebra.TensorProduct.lift_tmul]
  · apply AlgHom.ext
    intro z
    change q (algebraMap (R ⊗[L] R) B ((1 : R) ⊗ₜ[L] z)) = b z
    rw [hq]
    simp [e, Algebra.TensorProduct.lift_tmul]

#print axioms firstDeuringRealChordLiftN7
end Q484.Crystal.NeroFirstCopy
