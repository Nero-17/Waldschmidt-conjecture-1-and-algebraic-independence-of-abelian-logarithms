import Q484.HeightFull.N7LocalBoundarySource
import Q484.Projection.TorsorSection

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
local notation "L₀" => AlgebraicClosure K
local notation "X₀" => actualArrowTest L₀ A.variety
local notation "p₀" => actualArrowFirst L₀ A.variety

theorem n7LocalAffineBoundary (U V : A.variety.left.Opens) (cov : U ⊔ V = ⊤)
    (hU : IsAffine U.toScheme) (hV : IsAffine V.toScheme)
    (span :
      let P := (p₀).left ⁻¹ᵁ U
      let Q := (p₀).left ⁻¹ᵁ V
      let a := bostBaseOpenLE X₀ (inf_le_left (a := P) (b := Q))
      let b := bostBaseOpenLE X₀ (inf_le_right (a := P) (b := Q))
      let W := bostBaseOpen X₀ (P ⊓ Q)
      let σ := a ≫ bostBaseOpenMap X₀ P ≫ actualArrowSecond L₀ A.variety
      ∃ z : Γ(W.left,⊤), ∀ q : Γ(W.left,⊤), ∃ c : L₀, ∃ h k,
        a.left.appTop h - b.left.appTop k =
          q - z * σ.left.appTop ((Scheme.ΓSpecIso (.of L₀)).inv c)) :
    N7AtlasLocalInput A := by
  refine n7LocalBoundarySource U V cov ?_ span
  intro F
  letI : IsAffine (bostBaseOpen A.variety U).left := hU
  letI : IsAffine (bostBaseOpen A.variety V).left := hV
  obtain ⟨s,hs⟩ := Q484.Projection.affineLift F (bostBaseOpenMap A.variety U)
  obtain ⟨t,ht⟩ := Q484.Projection.affineLift F (bostBaseOpenMap A.variety V)
  exact ⟨s,t,hs,ht⟩

#print axioms n7LocalAffineBoundary
end Q484.HeightFull
