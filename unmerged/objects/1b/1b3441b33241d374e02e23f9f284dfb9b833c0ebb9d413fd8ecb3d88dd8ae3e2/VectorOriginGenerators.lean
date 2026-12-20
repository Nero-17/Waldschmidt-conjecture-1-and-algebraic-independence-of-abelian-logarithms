import Q484.Projection.ChartPullback

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry MvPolynomial Q484.Projection.ProjectiveChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem vectorOriginGeneratorsOfSurj {K R : Type} [Field K] [CommRing R] [Algebra K R]
    (q : poly K (1 : Fin 3) →ₐ[K] R) (hq : Function.Surjective q) :
    Algebra.adjoin K ({-q (X ⟨0,by decide⟩),-q (X ⟨2,by decide⟩)} : Set R) = ⊤ := by
  let S := Algebra.adjoin K ({-q (X ⟨0,by decide⟩),-q (X ⟨2,by decide⟩)} : Set R)
  have mem (i : {k : Fin 3 // k ≠ 1}) : q (X i) ∈ S := by
    have h : -q (X i) ∈ S := by
      apply Algebra.subset_adjoin
      have hi : i = ⟨0,by decide⟩ ∨ i = ⟨2,by decide⟩ := by
        rcases i with ⟨i,hi⟩
        fin_cases i
        · exact Or.inl rfl
        · exact (hi rfl).elim
        · exact Or.inr rfl
      rcases hi with rfl|rfl <;> simp
    simpa using S.neg_mem h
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

theorem vectorOriginGenerators {K : Type} [Field K] (A : Over (Spec (.of K)))
    (e : A.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.hom) :
    let i := (1 : Fin 3)
    ∃ _ : Algebra K Γ(A.left,e ⁻¹ᵁ U K i),
      ((affine_U K i).preimage e).isoSpec.inv ≫ (e ⁻¹ᵁ U K i).ι ≫ A.hom =
        Spec.map (CommRingCat.ofHom (algebraMap K Γ(A.left,e ⁻¹ᵁ U K i))) ∧
      Algebra.adjoin K ({-e.app (U K i) (sectionEquiv K i (ratio K i 0)),
        -e.app (U K i) (sectionEquiv K i (ratio K i 2))} : Set Γ(A.left,e ⁻¹ᵁ U K i)) = ⊤ := by
  intro i
  obtain ⟨alg,_,hp,q,hq,eq⟩ := chartPullback A e he i
  refine ⟨alg,hp,?_⟩
  have gen := vectorOriginGeneratorsOfSurj q hq
  rw [eq,eq,chartEquiv_X,chartEquiv_X] at gen
  exact gen

#print axioms vectorOriginGenerators
end Q484.HeightFull
