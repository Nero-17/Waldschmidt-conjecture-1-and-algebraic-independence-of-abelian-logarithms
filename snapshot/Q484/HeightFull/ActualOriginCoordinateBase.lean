import Q484.HeightFull.ActualOriginCoordinate
import Q484.HeightFull.ActualAffineCoordinatePullback

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

theorem actualOriginCoordinateBase {K : Type} [Field K] [Algebra K ℂ]
    (V : Over (Spec (.of K))) [IsAffine V.left] (S : Set Γ(V.left,⊤))
    (gen : letI := vectorOpenAlgebra V; Algebra.adjoin K S = ⊤) :
    letI : Algebra ℂ Γ(pullback V.hom (fieldSpecMap K ℂ),⊤) := vectorOpenAlgebra (K:=ℂ) (Over.mk (pullback.snd V.hom (fieldSpecMap K ℂ)))
    Algebra.adjoin ℂ ((pullback.fst V.hom (fieldSpecMap K ℂ)).appTop '' S) = ⊤ := by
  letI := vectorOpenAlgebra V
  letI : Algebra ℂ Γ(pullback V.hom (fieldSpecMap K ℂ),⊤) := vectorOpenAlgebra (K:=ℂ) (Over.mk (pullback.snd V.hom (fieldSpecMap K ℂ)))
  let a := pullback.fst V.hom (fieldSpecMap K ℂ)
  let b := pullback.snd V.hom (fieldSpecMap K ℂ)
  let B := Algebra.adjoin ℂ (a.appTop '' S)
  have right (x : Γ(Spec (.of ℂ),⊤)) : b.appTop x ∈ B := by
    have h := B.algebraMap_mem ((Scheme.ΓSpecIso (.of ℂ)).hom x)
    change b.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv ((Scheme.ΓSpecIso (.of ℂ)).hom x)) ∈ B at h
    rw [show (Scheme.ΓSpecIso (.of ℂ)).inv ((Scheme.ΓSpecIso (.of ℂ)).hom x) = x from
      ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of ℂ)).hom_inv_id x] at h
    exact h
  have left (x : Γ(V.left,⊤)) : a.appTop x ∈ B := by
    have hx : x ∈ Algebra.adjoin K S := by
      change Algebra.adjoin K S = ⊤ at gen
      rw [gen]
      exact Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin ⟨y,hy,rfl⟩
    | algebraMap c =>
      change a.appTop (V.hom.appTop ((Scheme.ΓSpecIso (.of K)).inv c)) ∈ B
      have h : a ≫ V.hom = b ≫ fieldSpecMap K ℂ := pullback.condition
      rw [← CommRingCat.comp_apply,← Scheme.Hom.comp_appTop,h,Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply]
      exact right _
    | add x y _ _ ix iy => rw [map_add]; exact B.add_mem ix iy
    | mul x y _ _ ix iy => rw [map_mul]; exact B.mul_mem ix iy
  apply top_unique
  intro z _
  have incl : Set.range a.appTop.hom ∪ Set.range b.appTop.hom ⊆ B.toSubring := by
    rintro _ (⟨x,rfl⟩ | ⟨x,rfl⟩)
    · exact left x
    · exact right x
  exact (Subring.closure_le.mpr incl) (actualAffineCoordinatePullback V.hom z)

#print axioms actualOriginCoordinateBase
end Q484.HeightFull
