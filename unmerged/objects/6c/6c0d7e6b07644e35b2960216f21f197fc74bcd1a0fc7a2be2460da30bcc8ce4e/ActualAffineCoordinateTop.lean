import Q484.HeightFull.VectorOriginGenerators
import Q484.HeightFull.VectorOpenTower
import Q484.Local.HyperplaneChart
import Q484.AddFibre.FromSpec

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry MvPolynomial Q484.Projection.ProjectiveChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem actualAffineGeneratorsOfSurj {K R : Type} [Field K] [CommRing R] [Algebra K R]
    (q : poly K (2 : Fin 3) →ₐ[K] R) (hq : Function.Surjective q) :
    Algebra.adjoin K ({q (X ⟨0,by decide⟩),q (X ⟨1,by decide⟩)} : Set R) = ⊤ := by
  let S := Algebra.adjoin K ({q (X ⟨0,by decide⟩),q (X ⟨1,by decide⟩)} : Set R)
  have mem (i : {k : Fin 3 // k ≠ 2}) : q (X i) ∈ S := by
    have h : q (X i) ∈ S := by
      apply Algebra.subset_adjoin
      have hi : i = ⟨0,by decide⟩ ∨ i = ⟨1,by decide⟩ := by
        rcases i with ⟨i,hi⟩
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hi rfl).elim
      rcases hi with rfl|rfl <;> simp
    exact h
  apply top_unique
  intro r htop
  clear htop
  obtain ⟨p,rfl⟩ := hq r
  induction p using MvPolynomial.induction_on with
  | C a =>
    change q (algebraMap K _ a) ∈ S
    rw [q.commutes]
    exact S.algebraMap_mem a
  | add p r hp hr =>
    rw [map_add]
    exact S.add_mem hp hr
  | mul_X p i hp =>
    rw [map_mul]
    exact S.mul_mem hp (mem i)

end Q484.HeightFull
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart Q484.Local
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

theorem actualAffineTopGen {K : Type} [Field K] (A : AbelianVariety K)
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom) :
    let O := e ⁻¹ᵁ U K 2
    letI : Algebra K Γ(O.toScheme,⊤) := vectorOpenAlgebra (vectorOpen A O)
    Algebra.adjoin K ({O.topIso.inv (hyperplaneEq e 2 0),
      O.topIso.inv (hyperplaneEq e 2 1)} : Set Γ(O.toScheme,⊤)) = ⊤ := by
  intro O
  letI : Algebra K Γ(O.toScheme,⊤) := vectorOpenAlgebra (vectorOpen A O)
  obtain ⟨alg,_,hp,q,hq,eq⟩ := chartPullback A.variety e he 2
  have ho : IsAffineOpen O := (affine_U K 2).preimage e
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
  have gen := actualAffineGeneratorsOfSurj (l.comp q) (hl.comp hq)
  rw [AlgHom.comp_apply,AlgHom.comp_apply,eq,eq,chartEquiv_X,chartEquiv_X] at gen
  exact gen

#print axioms actualAffineTopGen
end Q484.HeightFull

