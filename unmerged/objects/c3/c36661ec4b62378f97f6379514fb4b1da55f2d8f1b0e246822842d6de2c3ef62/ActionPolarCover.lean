import Q484.HeightFull.ActionPolarCoord
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {K F : Type} [Field K] [Field F]
    {C : AbelianVariety K} {T : Over (Spec (CommRingCat.of K))} [GrpObj T]
    [IsCommMonObj T]
    [Algebra K F] [Algebra K ℂ] [Algebra F ℂ] [IsScalarTower K F ℂ]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
local notation "G" => schemePoints T (Over.mk (fieldSpecMap K ℂ))
open Q484.Height.IntegralTorus
local notation "H" => schemePoints C.variety (Over.mk (fieldSpecMap K F))
local notation "V" => schemePoints T (Over.mk (fieldSpecMap K F))

open Q484.Height Q484.Height.MarkedUnit Filter Topology






theorem actionPolarCover (x : schemePoints C.variety (Over.mk (𝟙 (Spec (.of K))))) (r : E)
    (hr : restrictPoints C.variety (fieldPointArrow K ℂ) x = r)
    (P : C.variety.left.Opens) (hP : (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ P)
    (y : C.variety.left) :
    ∃ (U : C.variety.left.Opens) (b c : Bool), y ∈ U ∧
       ∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U →
        polarDomain (C:=C) P b a ∧ polarDomain (C:=C) P c (a+r) := by
  have aux (z : C.variety.left) : ∃ (O : C.variety.left.Opens) (b : Bool), z ∈ O ∧
      ∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O → polarDomain (C:=C) P b a := by
    by_cases hp : z ∈ P
    · exact ⟨P,true,hp,fun _ h => h⟩
    let o : schemePoints C.variety (Over.mk (𝟙 (Spec (.of K)))) := 0
    have ho : o.toMul.left ≫ C.variety.hom = 𝟙 (Spec (.of K)) := Over.w o.toMul
    have : IsClosedImmersion (o.toMul.left ≫ C.variety.hom) := by
      rw [ho]
      change IsClosedImmersion (𝟙 (Spec (.of K)))
      infer_instance
    have : IsClosedImmersion o.toMul.left := IsClosedImmersion.of_comp o.toMul.left C.variety.hom
    let D : C.variety.left.Opens := ⟨_,(Scheme.Hom.isClosedEmbedding o.toMul.left).isClosed_range.isOpen_compl⟩
    have he : (0 : E).toMul.left = fieldSpecMap K ℂ ≫ o.toMul.left :=
      congrArg (fun a : E => a.toMul.left) (map_zero (restrictPoints C.variety (fieldPointArrow K ℂ))).symm
    refine ⟨D,false,?_,?_⟩
    · rintro ⟨t,rfl⟩
      apply hp
      rw [he] at hP
      rw [show t = fieldSpecMap K ℂ (⊥ : PrimeSpectrum ℂ) from @Subsingleton.elim (PrimeSpectrum K) _ _ _]
      exact hP
    · intro a h
      change a ≠ 0
      rintro rfl
      rw [he] at h
      exact h ⟨_,rfl⟩
  obtain ⟨A,b,ha,hb⟩ := aux y
  obtain ⟨B,c,hc,hd⟩ := aux ((pointTranslation x).left y)
  refine ⟨A ⊓ ((pointTranslation x).left ⁻¹ᵁ B),b,c,⟨ha,hc⟩,fun a h => ⟨hb a h.1,hd _ ?_⟩⟩
  have ht : (a.toMul ≫ pointTranslation x).left (⊥ : PrimeSpectrum ℂ) ∈ B := h.2
  rw [actionTranslationComplex C x a,hr] at ht
  exact ht

#print axioms actionPolarCover
end Q484.HeightFull
