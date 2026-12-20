import Q484.HeightFull.VectorOriginGenerators
import Q484.HeightFull.VectorOpenTower
import Q484.Local.HyperplaneChart
import Q484.AddFibre.FromSpec

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart Q484.Local
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

theorem vectorOriginTopGen {K : Type} [Field K] (A : AbelianVariety K)
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom) :
    let O := e ⁻¹ᵁ U K 1
    letI : Algebra K Γ(O.toScheme,⊤) := vectorOpenAlgebra (vectorOpen A O)
    Algebra.adjoin K ({-O.topIso.inv (hyperplaneEq e 1 0),
      -O.topIso.inv (hyperplaneEq e 1 2)} : Set Γ(O.toScheme,⊤)) = ⊤ := by
  intro O
  letI : Algebra K Γ(O.toScheme,⊤) := vectorOpenAlgebra (vectorOpen A O)
  obtain ⟨alg,_,hp,q,hq,eq⟩ := chartPullback A.variety e he 1
  have ho : IsAffineOpen O := (affine_U K 1).preimage e
  let t := ho.isoSpec.inv
  have ht : O.topIso.inv ≫ t.appTop = (Scheme.ΓSpecIso Γ(A.variety.left,O)).inv := by
    have hv : O.topIso.inv = O.ι.appLE O ⊤ O.ι_preimage_self.ge := by
      rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
      congr 1
    have happ : t.appLE ⊤ ⊤ le_rfl = t.appTop := Scheme.Hom.appLE_eq_app t (U := ⊤)
    rw [hv,← happ,Scheme.Hom.appLE_comp_appLE]
    exact Q484.AddFibre.fromSpec_appLE_self ho _
  have hc : CommRingCat.ofHom (algebraMap K Γ(A.variety.left,O)) ≫ O.topIso.inv =
      (Scheme.ΓSpecIso (.of K)).inv ≫ (vectorOpen A O).hom.appTop := by
    haveI : IsIso t := by unfold t; infer_instance
    apply (cancel_mono t.appTop).mp
    rw [Category.assoc,ht,Category.assoc,← Scheme.Hom.comp_appTop]
    change _ = (Scheme.ΓSpecIso (.of K)).inv ≫ (ho.isoSpec.inv ≫ O.ι ≫ A.variety.hom).appTop
    rw [hp]
    exact Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap K Γ(A.variety.left,O)))
  let l : Γ(A.variety.left,O) →ₐ[K] Γ(O.toScheme,⊤) :=
    { O.topIso.inv.hom with commutes' := fun k => ConcreteCategory.congr_hom hc k }
  have hl : Function.Surjective l := by
    intro x
    exact ⟨O.topIso.hom x,ConcreteCategory.congr_hom O.topIso.hom_inv_id x⟩
  have gen := vectorOriginGeneratorsOfSurj (l.comp q) (hl.comp hq)
  rw [AlgHom.comp_apply,AlgHom.comp_apply,eq,eq,chartEquiv_X,chartEquiv_X] at gen
  exact gen

#print axioms vectorOriginTopGen
end Q484.HeightFull
