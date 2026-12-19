import Q484.HeightFull.VectorOpenPivot
import Q484.HeightFull.VectorOriginTopGen

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart Q484.Local
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem actualOriginRatioEq {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (j : Fin 3) :
    vectorOpenPivotRatio e j = (e ⁻¹ᵁ U K 1).topIso.inv (hyperplaneEq e 1 j) := by
  let O := e ⁻¹ᵁ U K 1
  have ho : IsAffineOpen O := (affine_U K 1).preimage e
  let t := ho.isoSpec.inv
  have ht : O.topIso.inv ≫ t.appTop = (Scheme.ΓSpecIso Γ(A.variety.left,O)).inv := by
    have hv : O.topIso.inv = O.ι.appLE O ⊤ O.ι_preimage_self.ge := by
      rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
      congr 1
    have happ : t.appLE ⊤ ⊤ le_rfl = t.appTop := Scheme.Hom.appLE_eq_app t (U := ⊤)
    rw [hv,← happ,Scheme.Hom.appLE_comp_appLE]
    exact Q484.AddFibre.fromSpec_appLE_self ho _
  let a := hyperplaneEq e 1 j
  change ho.isoSpec.hom.appTop ((Scheme.ΓSpecIso Γ(A.variety.left,O)).inv a) = O.topIso.inv a
  rw [← ht,CommRingCat.comp_apply,← CommRingCat.comp_apply,← Scheme.Hom.comp_appTop]
  unfold t
  rw [ho.isoSpec.hom_inv_id,Scheme.Hom.id_appTop,CommRingCat.id_apply]

#print axioms actualOriginRatioEq
end Q484.HeightFull
