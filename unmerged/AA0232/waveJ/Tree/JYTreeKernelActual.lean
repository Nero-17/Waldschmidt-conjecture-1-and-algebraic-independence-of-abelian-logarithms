import JXTreeTransport
import JVTreeOrigin
import JVTreeSchemePoint
import JUTreeBaseChange

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Q484.Geometry.AbelianVariety

theorem tree_kernel_origin_iff {K L : Type} [Field K] [Field L] [Algebra K L]
    (B : AbelianVariety K) (x : B.pointsOver L) :
    (2 : ℕ) • x = 0 ↔ x.toMul.left ≫ (B.multiplication 2).left =
      fieldSpecMap K L ≫ (0 : B.points).toMul.left := by
  rw [B.pointsOver_nsmul_zero_iff_comp 2 x, B.tree_origin_base_change L, Nat.cast_ofNat]

theorem tree_kernel_actual_branch {K k C R V Y Z Idx : Type}
    [Field K] [Field k] [Field C] [Algebra K k] [Algebra K C] [Algebra k C]
    [IsScalarTower K k C] [IsAlgClosed k]
    [CommRing R] [Algebra k R] [Module.Finite k R]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup Y] [AddCommGroup Z]
    (B : AbelianVariety K) (e : B.pointsOver k ≃+ Y) (ec : B.pointsOver C ≃+ Z)
    (q : V →+ Z) (basis : Module.Basis Idx ℤ q.ker) (i : Idx)
    (points : {x : B.pointsOver k // (2 : ℕ) • x = 0} ≃ (R →ₐ[k] k))
    (complexPoints : {x : B.pointsOver C // (2 : ℕ) • x = 0} ≃
      (C ⊗[k] R →ₐ[C] C)) :
    ∃ y : Y, y ≠ 0 ∧ (2 : ℕ) • y = 0 :=
  Q484.Curve.lattice_base_change_branch q basis i
    ((B.tree_two_kernel_transport e).symm.trans points)
    ((B.tree_two_kernel_transport ec).symm.trans complexPoints)

end Q484.Geometry.AbelianVariety
