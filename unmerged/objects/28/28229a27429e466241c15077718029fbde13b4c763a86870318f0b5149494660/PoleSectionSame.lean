import Q484.HeightComplex.PoleRootFibre
import Q484.HeightFull.MarkedUnitOrbitNatural
import Q484.HeightFull.MarkedUnitExtendSection
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Height
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {K F A : Type} [Field K] [Field F] [Algebra K F] [AddCommGroup A]
  {B T : Over (Spec (CommRingCat.of K))} [GrpObj B] [IsCommMonObj B]
  [GrpObj T] [IsCommMonObj T]
local notation "src" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
local notation "tgt" => Over.mk (fieldSpecMap K F)
theorem hpSectionSame (p : T ⟶ B) [IsMonHom p]
    (s₀ : schemePoints B src → schemePoints T src)
    (hs₀ : ∀ b, markedGroundMap p (s₀ b) = b)
    (D : SigmaExtension A F) (q : A)
    (κ : (mapFieldPoints (L := F) p).ker ≃+ Additive Fˣ)
    (S : schemePoints B tgt → schemePoints T tgt)
    (hs : ∀ b, mapFieldPoints p (S b) = b) (φ : schemePoints B tgt →+ A)
    (hμ : ∀ a b, κ ⟨S a + S b - S (a+b), by
      change mapFieldPoints p _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ a) (φ b) q)
    (ψ : schemePoints T tgt →+ D.Point q)
    (he : D.sectionLift q (mapFieldPoints p) κ S hs φ hμ = ψ)
    (hz : ∀ b, ψ (restrictPoints T (fieldPointArrow K F) (s₀ b)) =
      D.zeroSection q (φ (restrictPoints B (fieldPointArrow K F) b))) (b : schemePoints B src) :
    restrictPoints T (fieldPointArrow K F) (s₀ b) = S (restrictPoints B (fieldPointArrow K F) b) := by
  let a := restrictPoints B (fieldPointArrow K F) b
  have hu := D.sectionLift_fibre q (mapFieldPoints p) κ S hs φ hμ a (D.zeroSection q (φ a)) rfl
  apply hu.unique
  · exact ⟨(markedOrbitNatural F p (s₀ b)).symm.trans (congrArg (restrictPoints B
      (fieldPointArrow K F)) (hs₀ b)),by rw [he]; exact hz b⟩
  · exact ⟨hs a,D.sectionLift_section q (mapFieldPoints p) κ S hs φ hμ a⟩
#print axioms hpSectionSame
end Q484.HeightFull
