import Q484.HeightFull.ActualAffineCoordinateTop
import Q484.HeightFull.ActualOriginCoordinateBase
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open Q484.Projection.ProjectiveChart Q484.Local
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem actualAffineCoordinatePolynomial {R : Type} [CommRing R] [Algebra ℂ R]
    (x y : R) (gen : Algebra.adjoin ℂ ({x,y} : Set R) = ⊤) (z : R) :
    ∃ P : MvPolynomial (Fin 2) ℂ, ∀ f : R →ₐ[ℂ] ℂ,
      f z = MvPolynomial.aeval ![f x,f y] P := by
  have hz : z ∈ Algebra.adjoin ℂ ({x,y} : Set R) := by rw [gen]; exact Algebra.mem_top
  induction hz using Algebra.adjoin_induction with
  | mem a ha =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · exact ⟨MvPolynomial.X 0,fun f => by simp⟩
    · exact ⟨MvPolynomial.X 1,fun f => by simp⟩
  | algebraMap c => exact ⟨MvPolynomial.C c,fun f => by simp⟩
  | add a b _ _ ia ib =>
    obtain ⟨P,hP⟩ := ia
    obtain ⟨Q,hQ⟩ := ib
    exact ⟨P + Q,fun f => by rw [map_add,map_add,hP,hQ]⟩
  | mul a b _ _ ia ib =>
    obtain ⟨P,hP⟩ := ia
    obtain ⟨Q,hQ⟩ := ib
    exact ⟨P * Q,fun f => by rw [map_mul,map_mul,hP,hQ]⟩

theorem actualAffineCoordinate {K : Type} [Field K] [Algebra K ℂ]
    (A : AbelianVariety K) (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom) :
    let O := e ⁻¹ᵁ U K 2
    let f := O.ι ≫ A.variety.hom
    let π := pullback.fst f (fieldSpecMap K ℂ)
    let ρ := pullback.snd f (fieldSpecMap K ℂ)
    ∀ z : Γ(pullback f (fieldSpecMap K ℂ),⊤),
    ∃ P : MvPolynomial (Fin 2) ℂ, ∀ a : Spec (.of ℂ) ⟶ pullback f (fieldSpecMap K ℂ),
      a ≫ ρ = 𝟙 _ →
      let val := fun w => (Scheme.ΓSpecIso (.of ℂ)).hom (a.appTop w)
      val z = MvPolynomial.aeval ![val (π.appTop (O.topIso.inv (hyperplaneEq e 2 0))),
        val (π.appTop (O.topIso.inv (hyperplaneEq e 2 1)))] P := by
  intro O f π ρ z
  haveI : IsAffine (vectorOpen A O).left := (affine_U K 2).preimage e
  letI : Algebra ℂ Γ(pullback f (fieldSpecMap K ℂ),⊤) := vectorOpenAlgebra (Over.mk ρ)
  have gen := actualOriginCoordinateBase (vectorOpen A O)
    {O.topIso.inv (hyperplaneEq e 2 0),O.topIso.inv (hyperplaneEq e 2 1)} (actualAffineTopGen A e he)
  change Algebra.adjoin ℂ (π.appTop '' ({O.topIso.inv (hyperplaneEq e 2 0), O.topIso.inv (hyperplaneEq e 2 1)} : Set Γ(O.toScheme,⊤))) = ⊤ at gen
  simp only [Set.image_insert_eq, Set.image_singleton] at gen
  obtain ⟨P,hP⟩ := actualAffineCoordinatePolynomial _ _ gen z
  refine ⟨P,?_⟩
  intro a ha
  let h : Γ(pullback f (fieldSpecMap K ℂ),⊤) →ₐ[ℂ] ℂ :=
    { (Scheme.ΓSpecIso (.of ℂ)).hom.hom.comp a.appTop.hom with
      commutes' := by
        intro c
        change (Scheme.ΓSpecIso (.of ℂ)).hom (a.appTop (ρ.appTop
          ((Scheme.ΓSpecIso (.of ℂ)).inv c))) = c
        have eq : ρ.appTop ≫ a.appTop = 𝟙 _ := by
          rw [← Scheme.Hom.comp_appTop,ha,Scheme.Hom.id_appTop]
        rw [show a.appTop (ρ.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c)) = (Scheme.ΓSpecIso (.of ℂ)).inv c from
          ConcreteCategory.congr_hom eq _]
        exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of ℂ)).inv_hom_id c }
  exact hP h

#print axioms actualAffineCoordinate
end Q484.HeightFull



