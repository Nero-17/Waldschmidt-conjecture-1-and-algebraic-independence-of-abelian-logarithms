import Q484.Geometry.Points

namespace Q484.HeightFull
variable {F : Type} [Field F] [NumberField F]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry

private theorem reduced_finite_tensor (L : Type) [Field L] [Algebra F L]
    (B : Type) [Field B] [Algebra F B] [Algebra.IsIntegral F B] [Algebra.FiniteType F B] :
    _root_.IsReduced (TensorProduct F L B) := by
  have : Algebra.IsAlgebraic F B := ⟨fun b => (Algebra.IsIntegral.isIntegral b).isAlgebraic⟩
  have : Algebra.FormallyUnramified F B :=
    Algebra.FormallyUnramified.of_isSeparable F B
  exact Algebra.FormallyUnramified.isReduced_of_field L _

private theorem reduced_algebraic_tensor (L : Type) [Field L] [Algebra F L]
    (K : Type) [Field K] [Algebra F K] [Algebra.IsAlgebraic F K] :
    _root_.IsReduced (TensorProduct F L K) := by
  apply _root_.IsReduced.tensorProduct_of_flat_of_forall_fg
  intro B hB
  letI : Algebra.FiniteType F B := B.fg_iff_finiteType.mp hB
  letI : Algebra.IsIntegral F B := by infer_instance
  exact @reduced_finite_tensor F _ _ L _ _ B
    (isField_of_isIntegral_of_isField' (R := F) (S := B) (Field.toIsField F)).toField
    (inferInstanceAs (Algebra F B)) (inferInstanceAs (Algebra.IsIntegral F B))
    (inferInstanceAs (Algebra.FiniteType F B))

private theorem field_geometrically_reduced (K : Type) [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] : GeometricallyReduced (fieldSpecMap F K) := by
  constructor
  intro L inst y Z fst snd hp
  obtain ⟨φ, rfl⟩ := Spec.map_surjective y
  letI : Algebra F L := φ.hom.toAlgebra
  let e := hp.isoPullback ≪≫ pullbackSymmetry _ _ ≪≫ pullbackSpecIso F L K
  letI := reduced_algebraic_tensor (F := F) L K
  exact isReduced_of_isOpenImmersion e.hom

private theorem baseFieldPullback {X : Scheme.{0}} (f : X ⟶ Spec (.of F))
    [AlgebraicGeometry.IsReduced X] [IsLocallyNoetherian X]
    (K : Type) [Field K] [Algebra F K] [Algebra.IsAlgebraic F K] :
    AlgebraicGeometry.IsReduced (pullback f (fieldSpecMap F K)) := by
  letI := field_geometrically_reduced (F := F) K
  letI : Flat (fieldSpecMap F K) :=
    (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap F K))).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance) |>.1
  infer_instance

theorem descendBase (Y : Over (Spec (.of F))) [AlgebraicGeometry.IsReduced Y.left]
    [LocallyOfFiniteType Y.hom] (K : Type) [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] :
    AlgebraicGeometry.IsReduced (pullback Y.hom (fieldSpecMap F K)) := by
  letI := isLocallyNoetherian_of_locallyOfFiniteType Y.hom
  exact baseFieldPullback Y.hom K

#print axioms descendBase
end Q484.HeightFull



