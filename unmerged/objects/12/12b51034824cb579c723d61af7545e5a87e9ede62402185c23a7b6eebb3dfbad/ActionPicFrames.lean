import Q484.HeightFull.ActionPicTrivial
import Q484.HeightFull.ActionPolarAwayTranslate
import Q484.HeightFull.ActionPolarHomCongr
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


open Q484.Height Q484.Height.MarkedUnit Filter Topology






open Q484.AddGraph Q484.Main Q484.Curve WeierstrassCurve.Projective

open Q484.Height.MarkedProjection

local notation "BK" => schemePoints C.variety (Over.mk (𝟙 (Spec (CommRingCat.of K))))

attribute [local instance] sectionAlgebra

theorem actionPicFrames [CharZero K]
    (e : C.variety.left ⟶ space (Fin 3) K)
    [IsClosedImmersion e] (g₂ g₃ : K)
    [(((markedShort g₂ g₃).baseChange K).baseChange ℂ).toAffine.IsElliptic]
    (u : C.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange K).baseChange ℂ).Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange K).baseChange ℂ),
      tripleToAffine (((markedShort g₂ g₃).baseChange K).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)

    (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left) (x : BK)
    {M : E → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module ℂ (M a)]
    (basis : ∀ a, M a ≃ₗ[ℂ] ℂ)
    (vec : ∀ a : E, (M a →ₗ[ℂ] M (a + restrictPoints C.variety (fieldPointArrow K ℂ) x)) ≃ {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left})
    (D : ActionPicTrivial L zero x basis vec (actionPolarOpen e (-g₃/4)) (actionPolarParam e (-g₃/4))) :
    ∀ (U : C.variety.left.Opens) (s t : Bool),
    U ≤ (if s then actionPolarOpen e (-g₃/4) else actionPolarAway C 0) →
    U ≤ (if t then ((pointTranslation x).left ⁻¹ᵁ actionPolarOpen e (-g₃/4)) else actionPolarAway C (-x)) →
    ActionPolarHomChart L zero (restrictPoints C.variety (fieldPointArrow K ℂ) x) basis vec U
      (polarGenerator e s) (polarGenerator e t) := by
  let dom := fun j : Bool => if j then actionPolarOpen e (-g₃/4) else actionPolarAway C 0
  let val := fun j : Bool => if j then D.generator else fun _ : E => (1 : ℂ)
  have frames : ∀ j, D.frame (dom j) (val j) := by
    rintro (_ | _)
    · exact D.away
    · exact D.near
  have coord : ∀ j (a : E), a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ dom j →
      val j a = polarGenerator e j a := by
    intro j a ha
    cases j
    · simp [val,polarGenerator]
    · by_cases h : a = 0
      · subst a
        simp [val,polarGenerator,D.origin]
      · change D.generator a = _
        rw [D.eval a ha h,actionPolarEval e (-g₃/4) u rep a ha]
        simp [polarGenerator,h]
  intro U s t hs ht
  have ht' : U ≤ ((pointTranslation x).left ⁻¹ᵁ dom t) := by
    cases t
    · change U ≤ ((pointTranslation x).left ⁻¹ᵁ actionPolarAway C 0)
      rw [actionPolarAwayTranslate]
      exact ht
    · exact ht
  apply actionPolarHomCongr (D.hom U _ _ _ _ (frames s) (frames t) hs ht')
  · exact fun a ha => coord s a (hs ha)
  · exact fun a ha => coord t _ (actionPolarTranslationMem x (dom t) a (ht' ha))

#print axioms actionPicFrames
end Q484.HeightFull
