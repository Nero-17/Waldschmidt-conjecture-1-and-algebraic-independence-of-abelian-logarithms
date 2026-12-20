import Q484.HeightFull.MarkedUnitSectionLift
import Q484.HeightFull.ActionFieldCover
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Geometry Q484.HeightFull

variable {K F : Type} [Field K] [Field F] [Algebra K F]
    {T B U : Over (Spec (.of K))} [GrpObj T] [IsCommMonObj T] [GrpObj B] [IsCommMonObj B]
    {A : Type} [AddCommGroup A]
local notation "X" => Over.mk (fieldSpecMap K F)
local notation "H" => schemePoints B X
local notation "V" => schemePoints T X

theorem rankArchSectionZero (D : SigmaExtension A F) (q : A)
    (p : V →+ H) (κ : p.ker ≃+ Additive Fˣ) (sF : H → V)
    (hs : ∀ a, p (sF a) = a) (φ : H →+ A)
    (hμ : ∀ a b, κ ⟨sF a + sF b - sF (a+b), by
      change p _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ a) (φ b) q)
    (incl : U ⟶ B) [Mono incl] (sT : U ⟶ T) (mark : H)
    (chart : ∀ b : H, b ≠ 0 → b ≠ mark → b ≠ -mark →
      ∃ v : X ⟶ U, v ≫ incl = b.toMul ∧ v ≫ sT = (sF b).toMul)
    (u : X ⟶ U) :
    let b : H := Additive.ofMul (u ≫ incl)
    b ≠ 0 → b ≠ mark → b ≠ -mark →
      D.sectionLift q p κ sF hs φ hμ (Additive.ofMul (u ≫ sT)) = D.zeroSection q (φ b) := by
  intro b h₀ h₁ h₂
  obtain ⟨v,hv,he⟩ := chart b h₀ h₁ h₂
  have h : v = u := (cancel_mono incl).mp hv
  subst v
  rw [he]
  exact D.sectionLift_section q p κ sF hs φ hμ b

#print axioms rankArchSectionZero
end Q484.Height
