import Q484.CrystalFull.TransportFreeSquare19
namespace Q484.CrystalFull
open Q484.Crystal Polynomial
open scoped TensorProduct
universe u
variable {R B U : Type u} [CommRing R] [CommRing B] [CommRing U]
    [Algebra R B] [Algebra R U] {L : Type*} {N : ℕ} {E : PrimitiveSystem R B U L}
    {I : Ideal U} {d : DividedPowers I} {pos : 0 < N} {hs : (N : U) = 0}

theorem freeTensorRead (H : TraceChartSystem E I d pos hs) (k i l : L) (t : B ⊗[R] B) :
    freeEval d _ (H.atlas.mem k l)
      (Algebra.TensorProduct.lift
        ((IsScalarTower.toAlgHom R U (DividedPowerAlgebra U U)).comp (E.f i))
        (((freePath pos hs).restrictScalars R).comp (H.atlas.path k))
        (fun _ _ => Commute.all _ _) t) =
    Algebra.TensorProduct.lift (E.f i) (E.f l) (fun _ _ => Commute.all _ _) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul a b =>
    rw [Algebra.TensorProduct.lift_tmul, map_mul, Algebra.TensorProduct.lift_tmul]
    exact congrArg₂ (· * ·) (DFunLike.congr_fun (freeEndpointSquare H k i l).1 a)
      (DFunLike.congr_fun (freeEndpointSquare H k i l).2 b)

theorem freeTensorDiagRead (H : TraceChartSystem E I d pos hs) (k i : L) (t : B ⊗[R] B) :
    freeEval d _ (H.atlas.mem k i)
      (Algebra.TensorProduct.lift
        ((IsScalarTower.toAlgHom R U (DividedPowerAlgebra U U)).comp (E.f i))
        (((freePath pos hs).restrictScalars R).comp (H.atlas.path k))
        (fun _ _ => Commute.all _ _) t) =
    E.f i (Algebra.TensorProduct.lift (AlgHom.id R B) (AlgHom.id R B)
      (fun _ _ => Commute.all _ _) t) := by
  rw [freeTensorRead]
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul a b => rw [Algebra.TensorProduct.lift_tmul,Algebra.TensorProduct.lift_tmul,map_mul]; rfl
#print axioms freeTensorRead
#print axioms freeTensorDiagRead
end Q484.CrystalFull
