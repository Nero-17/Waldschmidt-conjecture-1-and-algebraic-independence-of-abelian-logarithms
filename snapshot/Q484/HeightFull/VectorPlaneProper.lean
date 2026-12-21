import Q484.Projection.ProjectiveChart
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart MvPolynomial
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 900000

theorem vectorPlaneProper (K : Type) [Field K] : IsProper (projection (Fin 3) K) := by
  let R := ↥(grading (Fin 3) K 0)
  have bij : Function.Bijective (constants (Fin 3) K) := by
    refine ⟨fun _ _ h => C_injective _ _ (congrArg Subtype.val h),?_⟩
    intro p
    have hp : p.val ∈ homogeneousSubmodule (Fin 3) K 0 := p.property
    rw [homogeneousSubmodule_zero,Submodule.mem_one] at hp
    obtain ⟨c,hc⟩ := hp
    exact ⟨c,Subtype.ext hc⟩
  let r := RingEquiv.ofBijective (constants (Fin 3) K) bij
  have hi : IsIso (CommRingCat.ofHom (constants (Fin 3) K)) :=
    inferInstanceAs (IsIso r.toCommRingCatIso.hom)
  letI : Algebra K R := (constants (Fin 3) K).toAlgebra
  let tower : @IsScalarTower K R (MvPolynomial (Fin 3) K)
      Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq (R := K) (S := R) (A := MvPolynomial (Fin 3) K) fun _ => rfl
  haveI : Algebra.FiniteType R (MvPolynomial (Fin 3) K) :=
    Algebra.FiniteType.of_restrictScalars_finiteType K R _
  unfold projection
  infer_instance

#print axioms vectorPlaneProper
end Q484.HeightFull
