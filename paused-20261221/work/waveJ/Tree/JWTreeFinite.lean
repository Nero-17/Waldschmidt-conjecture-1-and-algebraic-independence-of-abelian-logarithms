import JVTreeAffineFinite
import JVTreeMilne

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Geometry.AbelianVariety

variable {K : Type} [Field K] (B : AbelianVariety K)

theorem two_origin_global_module_finite (milne : B.MilneFiniteFlat) :
    letI := ((pullback.snd (B.multiplication 2).left
      (0 : B.points).toMul.left).appTop.hom.comp
      (Scheme.ΓSpecIso (.of K)).inv.hom).toAlgebra
    Module.Finite K Γ(pullback (B.multiplication 2).left (0 : B.points).toMul.left, ⊤) := by
  haveI := B.two_fiber_finite milne (0 : B.points).toMul.left
  exact Q484.Curve.treeAffineGlobalModuleFinite (k := K)
    (pullback.snd (B.multiplication 2).left (0 : B.points).toMul.left)

end Q484.Geometry.AbelianVariety
