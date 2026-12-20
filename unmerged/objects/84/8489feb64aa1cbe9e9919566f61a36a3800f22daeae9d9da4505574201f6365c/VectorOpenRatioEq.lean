import Q484.HeightFull.VectorOpenPivot
import Q484.Local.HyperplaneChart
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Projection.ProjectiveChart
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

theorem vectorOpenRatioEq {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (j : Fin 3) :
    vectorOpenRatio e j = (e ⁻¹ᵁ U K 1).topIso.inv (hyperplaneEq e 1 j) := by
  let O := e ⁻¹ᵁ U K 1
  let a := hyperplaneEq e 1 j
  change ((affine_U K 1).preimage e).isoSpec.hom.appTop
    ((Scheme.ΓSpecIso (.of Γ(A.variety.left,O))).inv a) = O.topIso.inv a
  unfold IsAffineOpen.isoSpec
  simp only [Iso.trans_hom,Scheme.Hom.comp_appTop]
  trace_state

#print axioms vectorOpenRatioEq
end Q484.HeightFull
