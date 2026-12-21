import JVTreeSchemePoint
import JVTreeSections
import JVTreeOrigin

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Geometry.AbelianVariety

noncomputable def pointsOver_two_kernel_equiv_sections {K : Type} [Field K]
    (B : AbelianVariety K) (L : Type) [Field L] [Algebra K L] :
    {x : B.pointsOver L // (2 : ℕ) • x = 0} ≃
      {w : _ ⟶ pullback (B.multiplication 2).left (0 : B.points).toMul.left //
        w ≫ pullback.snd (B.multiplication 2).left (0 : B.points).toMul.left =
          fieldSpecMap K L} := by
  refine (B.pointsOver_two_kernel_equiv_scheme L).trans ?_
  rw [B.tree_origin_base_change L]
  exact Q484.Curve.treePullbackSections (B.multiplication 2).left
    (0 : B.points).toMul.left (fieldSpecMap K L) B.variety.hom B.variety.hom
    (Over.w (B.multiplication 2)) B.tree_origin_section

end Q484.Geometry.AbelianVariety
