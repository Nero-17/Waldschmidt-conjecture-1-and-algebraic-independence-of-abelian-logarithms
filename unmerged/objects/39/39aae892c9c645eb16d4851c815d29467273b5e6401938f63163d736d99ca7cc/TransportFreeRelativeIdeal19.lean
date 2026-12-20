import Q484.CrystalFull.TransportFreeTensorIdeal19
namespace Q484.CrystalFull
open Q484.Crystal Polynomial
open scoped TensorProduct
universe u
variable {R B U : Type u} [CommRing R] [CommRing B] [CommRing U]
    [Algebra R B] [Algebra R U] {L : Type*} {N : ℕ} {E : PrimitiveSystem R B U L}
    {I : Ideal U} {d : DividedPowers I} {pos : 0 < N} {hs : (N : U) = 0}

theorem freePathRelativeIdeal (H : TraceChartSystem E I d pos hs) (k i : L)
    (J : Ideal R) (hJ : J.map (algebraMap R U) ≤ I) :
    RingHom.ker (Algebra.TensorProduct.lift (AlgHom.id R B) (AlgHom.id R B)
      (fun _ _ => Commute.all _ _)).toRingHom ⊔ J.map (algebraMap R (B ⊗[R] B)) ≤
    I.comap ((((freeEval d 0 I.zero_mem).restrictScalars R).comp
      (Algebra.TensorProduct.lift
        ((IsScalarTower.toAlgHom R U (DividedPowerAlgebra U U)).comp (E.f i))
        (((freePath pos hs).restrictScalars R).comp (H.atlas.path k))
        (fun _ _ => Commute.all _ _))).toRingHom) := by
  apply sup_le
  · intro t ht
    exact freePathTensorIdeal H k i t ht
  · apply Ideal.map_le_iff_le_comap.mpr
    intro r hr

    change ((freeEval d 0 I.zero_mem).restrictScalars R)
      ((Algebra.TensorProduct.lift
        ((IsScalarTower.toAlgHom R U (DividedPowerAlgebra U U)).comp (E.f i))
        (((freePath pos hs).restrictScalars R).comp (H.atlas.path k))
        (fun _ _ => Commute.all _ _)) (algebraMap R (B ⊗[R] B) r)) ∈ I
    rw [AlgHom.commutes, AlgHom.commutes]
    exact hJ (Ideal.mem_map_of_mem (algebraMap R U) hr)

#print axioms freePathRelativeIdeal
end Q484.CrystalFull
