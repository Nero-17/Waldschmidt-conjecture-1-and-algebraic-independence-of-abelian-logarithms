import Mathlib

namespace Q484.HeightDisk
open Filter Topology
variable {K : Type*} [NontriviallyNormedField K]

theorem affineDerivativeY (E : WeierstrassCurve K) (x y : K → K) {q : K}
    (he : ∀ᶠ z in 𝓝 q, y z^2 + E.a₁*x z*y z + E.a₃*y z =
        x z^3 + E.a₂*x z^2 + E.a₄*x z + E.a₆)
    (hx : HasDerivAt x (2*y q + E.a₁*x q + E.a₃) q)
    (hne : 2*y q + E.a₁*x q + E.a₃ ≠ 0) (hy : DifferentiableAt K y q) :
    HasDerivAt y (3*x q^2 + 2*E.a₂*x q + E.a₄ - E.a₁*y q) q := by
  have hd := hy.hasDerivAt
  have hl := ((hd.pow 2).add ((hx.const_mul E.a₁).mul hd)).add (hd.const_mul E.a₃)
  have hr := (((hx.pow 3).add ((hx.pow 2).const_mul E.a₂)).add
    (hx.const_mul E.a₄)).add_const E.a₆
  have hc := hl.unique (hr.congr_of_eventuallyEq he)
  norm_num at hc
  convert hd using 1
  apply mul_left_cancel₀ hne
  linear_combination -hc

#print axioms affineDerivativeY
end Q484.HeightDisk
