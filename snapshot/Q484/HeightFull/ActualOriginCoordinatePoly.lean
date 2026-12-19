import Q484.HeightFull.ActualOriginCoordinateBase

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry MvPolynomial
open Q484.Projection.ProjectiveChart Q484.Local
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

theorem actualOriginCoordinatePoly {K : Type} [Field K] [Algebra K ℂ]
    (A : AbelianVariety K)
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (h : Γ((vectorOpen A (e ⁻¹ᵁ U K 1)).left,⊤))
    (V : A.variety.left.Opens) (ha : IsAffineOpen V) (hv : V ≤ e ⁻¹ᵁ U K 1)
    (eq : V = (e ⁻¹ᵁ U K 1).ι ''ᵁ ((e ⁻¹ᵁ U K 1).toScheme.basicOpen h)) :
    let O := e ⁻¹ᵁ U K 1
    let f := (vectorOpenLE A hv).left.appTop
    let a := pullback.fst (V.ι ≫ A.variety.hom) (fieldSpecMap K ℂ)
    letI : Algebra ℂ Γ(pullback (V.ι ≫ A.variety.hom) (fieldSpecMap K ℂ),⊤) := vectorOpenAlgebra (K:=ℂ) (Over.mk (pullback.snd (V.ι ≫ A.variety.hom) (fieldSpecMap K ℂ)))
    ∃ k : Γ((vectorOpen A V).left,⊤), f h * k = 1 ∧
      ∀ g : Γ(pullback (V.ι ≫ A.variety.hom) (fieldSpecMap K ℂ),⊤),
      ∃ P : MvPolynomial (Fin 3) ℂ,
        aeval ![a.appTop (f (-O.topIso.inv (hyperplaneEq e 1 0))),
          a.appTop (f (-O.topIso.inv (hyperplaneEq e 1 2))),a.appTop k] P = g := by
  intro O f a
  letI : Algebra ℂ Γ(pullback (V.ι ≫ A.variety.hom) (fieldSpecMap K ℂ),⊤) := vectorOpenAlgebra (K:=ℂ) (Over.mk (pullback.snd (V.ι ≫ A.variety.hom) (fieldSpecMap K ℂ)))
  haveI : IsAffine (vectorOpen A V).left := ha
  obtain ⟨k,hk,gen⟩ := actualOriginCoordinate A e he h V hv eq
  refine ⟨k,hk,?_⟩
  let s := f (-O.topIso.inv (hyperplaneEq e 1 0))
  let w := f (-O.topIso.inv (hyperplaneEq e 1 2))
  have full := actualOriginCoordinateBase (vectorOpen A V) {s,w,k} gen
  let R := Γ(pullback (V.ι ≫ A.variety.hom) (fieldSpecMap K ℂ),⊤)
  let v : Fin 3 → R := ![a.appTop s,a.appTop w,a.appTop k]
  have le : Algebra.adjoin ℂ (a.appTop '' ({s,w,k} : Set Γ(V.toScheme,⊤))) ≤
      (aeval v : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] R).range := by
    apply Algebra.adjoin_le
    rintro _ ⟨x,hx,rfl⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨X 0,aeval_X v 0⟩
    · exact ⟨X 1,aeval_X v 1⟩
    · exact ⟨X 2,aeval_X v 2⟩
  intro g
  apply le
  change Algebra.adjoin ℂ (a.appTop '' ({s,w,k} : Set Γ(V.toScheme,⊤))) = ⊤ at full
  rw [full]
  exact Algebra.mem_top

#print axioms actualOriginCoordinatePoly
end Q484.HeightFull
