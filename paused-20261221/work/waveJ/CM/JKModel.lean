import JCMFiber
import Q484.Height.WeierstrassAction
import Q484.Height.VectorTorsion

namespace Q484.JointCrystal
open Q484.Height WeierstrassCurve.Affine

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [DecidableEq K] [DecidableEq L] (W : WeierstrassCurve.Affine K)

theorem cm_base_point_injective :
    Function.Injective (weierstrassBasePoint W L) :=
  Point.map_injective (W' := W) (Algebra.ofId K L)

/-- Finite torsion labels on the two curves suffice for unique descent
of each division point, even when the labels are chosen independently. -/
theorem cm_weierstrass_fiber_of_labels {T : Type*} [Finite T] (n : ℕ)
    (left : killedBy n W.Point ≃ T)
    (right : killedBy n (Point (W.baseChange L)) ≃ T)
    (div : Function.Surjective (fun x : W.Point => n • x))
    (x : W.Point) (y : Point (W.baseChange L))
    (hy : n • y = weierstrassBasePoint W L x) :
    ∃! z : W.Point, n • z = x ∧ weierstrassBasePoint W L z = y :=
  cm_fiber_of_equal_labels (weierstrassBasePoint W L)
    (cm_base_point_injective (L := L) W) n left right div x y hy

end Q484.JointCrystal
