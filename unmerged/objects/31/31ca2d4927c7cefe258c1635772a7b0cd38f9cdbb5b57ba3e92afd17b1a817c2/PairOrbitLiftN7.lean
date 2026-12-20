import Mathlib
namespace Q484.JointCrystal
theorem pairOrbitLiftN7 {D R X K F : Type}
    [Fintype R] [Field K] [Field F] [Algebra K F]
    (g : F ≃ₐ[K] F) (p : Equiv.Perm X)
    (C : Matrix D D F) (Z : R → Matrix X X F)
    (hc : ∀ a b, g (C a b) = C a b)
    (hz : ∀ r, (Z r).map g = (Z r).submatrix p p) :
    let T : Matrix (D × (R → X)) (D × (R → X)) F :=
      Matrix.of fun a b =>
        C a.1 b.1 * ∏ r, Z r (a.2 r) (b.2 r)
    let e := fun a : D × (R → X) => (a.1, fun r => p (a.2 r))
    T.map g = T.submatrix e e := by
  intro T e
  ext a b
  simp only [T, e, Matrix.map_apply, Matrix.submatrix_apply,
    Matrix.of_apply, map_mul, map_prod, hc]
  congr 1
  apply Finset.prod_congr rfl
  intro r _
  exact congrArg (fun M : Matrix X X F => M (a.2 r) (b.2 r)) (hz r)
#print axioms pairOrbitLiftN7
end Q484.JointCrystal
