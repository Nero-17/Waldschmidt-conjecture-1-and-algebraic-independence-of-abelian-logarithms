import Mathlib

namespace Q484.CrystalFull

theorem descend72NormBasisN7 {K B n : Type*} [Field K] [CommRing B] [Algebra K B]
    [Fintype n] [DecidableEq n] (b : Module.Basis n K B)
    (φ : n → B →ₐ[K] K) (sep : Function.Injective (fun x : B => fun i => φ i x)) :
    (Matrix.of fun i j => φ i (b j)).det ≠ 0 := by
  let P : Matrix n n K := Matrix.of fun i j => φ i (b j)
  suffices IsUnit P by exact ((Matrix.isUnit_iff_isUnit_det P).mp this).ne_zero
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  have e : ∑ j, x j • b j = ∑ j, y j • b j := by
    apply sep
    funext i
    simpa only [map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, P,
      Matrix.of_apply, mul_comm] using congrFun h i
  funext i
  simpa [Finsupp.single_apply] using congrArg (fun z => b.repr z i) e
#print axioms descend72NormBasisN7
end Q484.CrystalFull
