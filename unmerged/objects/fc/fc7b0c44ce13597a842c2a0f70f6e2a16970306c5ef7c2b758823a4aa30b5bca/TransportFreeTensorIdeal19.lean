import Q484.CrystalFull.TransportFreeDiagonal19
namespace Q484.CrystalFull
open Q484.Crystal Polynomial
open scoped TensorProduct
universe u
variable {R B U : Type u} [CommRing R] [CommRing B] [CommRing U]
    [Algebra R B] [Algebra R U] {L : Type*} {N : ℕ} {E : PrimitiveSystem R B U L}
    {I : Ideal U} {d : DividedPowers I} {pos : 0 < N} {hs : (N : U) = 0}

theorem tensorDiagonalReduction {D : Type u} [CommRing D] [Algebra R D]
    (a b : B →ₐ[R] D) (ρ : D →+* U) (h : ∀ x, ρ (a x - b x) ∈ I)
    (t : B ⊗[R] B)
    (ht : Algebra.TensorProduct.lift (AlgHom.id R B) (AlgHom.id R B)
      (fun _ _ => Commute.all _ _) t = 0) :
    ρ (Algebra.TensorProduct.lift a b (fun _ _ => Commute.all _ _) t) ∈ I := by
  have e (x : B) : Ideal.Quotient.mk I (ρ (a x)) = Ideal.Quotient.mk I (ρ (b x)) :=
    Ideal.Quotient.eq.mpr (by rw [← map_sub]; exact h x)
  have he (s : B ⊗[R] B) :
      Ideal.Quotient.mk I (ρ (Algebra.TensorProduct.lift a b (fun _ _ => Commute.all _ _) s)) =
      Ideal.Quotient.mk I (ρ (a (Algebra.TensorProduct.lift (AlgHom.id R B) (AlgHom.id R B)
        (fun _ _ => Commute.all _ _) s))) := by
    induction s using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x y =>
      simp only [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, map_mul]
      rw [e y]
    | add x y hx hy => simp only [map_add, hx, hy]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [he, ht, map_zero, map_zero, map_zero]

theorem freePathTensorIdeal (H : TraceChartSystem E I d pos hs) (k i : L) (t : B ⊗[R] B)
    (ht : Algebra.TensorProduct.lift (AlgHom.id R B) (AlgHom.id R B)
      (fun _ _ => Commute.all _ _) t = 0) :
    freeEval d 0 I.zero_mem (Algebra.TensorProduct.lift
      ((IsScalarTower.toAlgHom R U (DividedPowerAlgebra U U)).comp (E.f i))
      (((freePath pos hs).restrictScalars R).comp (H.atlas.path k))
      (fun _ _ => Commute.all _ _) t) ∈ I :=
  tensorDiagonalReduction
    ((IsScalarTower.toAlgHom R U (DividedPowerAlgebra U U)).comp (E.f i))
    (((freePath pos hs).restrictScalars R).comp (H.atlas.path k))
    (freeEval d 0 I.zero_mem).toRingHom (freePathDiagonal H k i) t ht

#print axioms freePathTensorIdeal
end Q484.CrystalFull

