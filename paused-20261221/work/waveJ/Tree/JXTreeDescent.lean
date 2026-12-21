import JXTreeGlobal
import JWTreeFinite
import JWTreeRepresent

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Geometry.AbelianVariety

theorem two_origin_descent {k F C : Type} [Field k] [Field F] [Field C]
    [Algebra k F] [Algebra k C] [Algebra F C] [IsScalarTower k F C]
    [IsAlgClosed F] (B : AbelianVariety k) (milne : B.MilneFiniteFlat)
    (branch : ∃ z : B.pointsOver C, z ≠ 0 ∧ (2 : ℕ) • z = 0) :
    ∃ y : B.pointsOver F, y ≠ 0 ∧ (2 : ℕ) • y = 0 := by
  letI := ((pullback.snd (B.multiplication 2).left
    (0 : B.points).toMul.left).appTop.hom.comp
    (Scheme.ΓSpecIso (.of k)).inv.hom).toAlgebra
  haveI : IsAffine (fieldSource k).left := by
    change IsAffine (Spec (CommRingCat.of k))
    infer_instance
  haveI := B.two_fiber_affine milne (0 : B.points).toMul.left
  haveI := B.two_origin_global_module_finite milne
  exact Q484.JTreeDescent.represented_two_descent B
    (B.pointsOver_two_kernel_equiv_global F)
    (B.pointsOver_two_kernel_equiv_global C) branch

end Q484.Geometry.AbelianVariety
