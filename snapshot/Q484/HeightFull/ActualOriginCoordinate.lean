import Q484.HeightFull.VectorOriginTopGen
import Q484.HeightFull.VectorOriginDomain

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart Q484.Local
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

theorem actualOriginCoordinateRing {K R B : Type} [Field K] [CommRing R] [CommRing B]
    [Algebra K R] [Algebra K B] [Algebra R B] [IsScalarTower K R B]
    (s w h : R) [IsLocalization.Away h B]
    (gen : Algebra.adjoin K ({s,w} : Set R) = ⊤) :
    ∃ k : B, algebraMap R B h * k = 1 ∧
      Algebra.adjoin K ({algebraMap R B s,algebraMap R B w,k} : Set B) = ⊤ := by
  have unit : IsUnit (algebraMap R B h) :=
    IsLocalization.map_units B (⟨h,1,pow_one h⟩ : Submonoid.powers h)
  obtain ⟨k,hk⟩ := unit.exists_right_inv
  refine ⟨k,hk,top_unique ?_⟩
  let S := Algebra.adjoin K ({algebraMap R B s,algebraMap R B w,k} : Set B)
  have reg (a : R) : algebraMap R B a ∈ S := by
    have ha : a ∈ Algebra.adjoin K ({s,w} : Set R) := by rw [gen]; exact Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> exact Algebra.subset_adjoin (by simp)
    | algebraMap c =>
      rw [← IsScalarTower.algebraMap_apply K R B]
      exact S.algebraMap_mem c
    | add x y _ _ ix iy => rw [map_add]; exact S.add_mem ix iy
    | mul x y _ _ ix iy => rw [map_mul]; exact S.mul_mem ix iy
  intro f _
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj h f
  have hi : k ∈ S := Algebra.subset_adjoin (by simp)
  have m := S.mul_mem (reg a) (S.pow_mem hi n)
  rw [← ha,mul_assoc,← mul_pow,hk,one_pow,mul_one] at m
  exact m

theorem actualOriginCoordinate {K : Type} [Field K] (A : AbelianVariety K)
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (h : Γ((vectorOpen A (e ⁻¹ᵁ U K 1)).left,⊤))
    (V : A.variety.left.Opens) (hv : V ≤ e ⁻¹ᵁ U K 1)
    (eq : V = (e ⁻¹ᵁ U K 1).ι ''ᵁ ((e ⁻¹ᵁ U K 1).toScheme.basicOpen h)) :
    let O := e ⁻¹ᵁ U K 1
    letI := vectorOpenAlgebra (vectorOpen A V)
    let f := (vectorOpenLE A hv).left.appTop
    ∃ k : Γ((vectorOpen A V).left,⊤), f h * k = 1 ∧
      Algebra.adjoin K ({f (-O.topIso.inv (hyperplaneEq e 1 0)),
        f (-O.topIso.inv (hyperplaneEq e 1 2)),k} : Set Γ((vectorOpen A V).left,⊤)) = ⊤ := by
  intro O
  letI := vectorOpenAlgebra (vectorOpen A O)
  letI := vectorOpenAlgebra (vectorOpen A V)
  letI := (vectorOpenLE A hv).left.appTop.hom.toAlgebra
  obtain ⟨tower,loc,_⟩ := vectorOpenTower A O V hv ((affine_U K 1).preimage e) h eq
  letI := tower
  letI := loc
  exact actualOriginCoordinateRing (B:=Γ((vectorOpen A V).left,⊤))
    _ _ h (vectorOriginTopGen A e he)

#print axioms actualOriginCoordinate
end Q484.HeightFull
