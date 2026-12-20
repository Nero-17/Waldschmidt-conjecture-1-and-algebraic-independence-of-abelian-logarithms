import Q484.CrystalFull.TransportAugmentedRead
namespace Q484.CrystalFull
open Q484.Crystal Polynomial KaehlerDifferential
universe u
set_option maxHeartbeats 5500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
variable {R : Type u} [CommRing R] {D₀ : Ideal R} {g : DividedPowers D₀}
    {N q : ℕ} {A W : WeierstrassCurve.Affine R} [A.IsElliptic] [W.IsElliptic]

theorem mixedBoundary (P : TraceFrobAction g N A W q) (v w : R × R)
    (eij : pdAffineIntersection A) :
    let z := ((traceTransportBasis W).vector v).val
    ∀ (closed : kahlerTotalNext R A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A)
      ((P.cover.left.pull P.start z.1.1,P.cover.right.pull P.stop z.1.2),eij) = 0),
    (curveCechForms R A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A)).symm
      (Submodule.Quotient.mk ⟨((P.cover.left.pull P.start z.1.1,
        P.cover.right.pull P.stop z.1.2),eij),closed⟩) = (traceTransportBasis A).equiv w →
    ∃ b : A.CoordinateRing × pdInfinityRing A,
      ((P.cover.left.pull P.start z.1.1,P.cover.right.pull P.stop z.1.2),eij) -
        ((traceTransportBasis A).vector w).val =
          kahlerTotalD R A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A) b := by
  intro z closed hw
  let Z := cechBoundaries (kahlerTotalD R A.CoordinateRing (pdInfinityRing A)
    (pdAffineIntersection A)) _ (kahlerTotalSquare R A.CoordinateRing (pdInfinityRing A)
      (pdAffineIntersection A))
  have e : Submodule.Quotient.mk (p := Z) ⟨((P.cover.left.pull P.start z.1.1,
      P.cover.right.pull P.stop z.1.2),eij),closed⟩ =
      Submodule.Quotient.mk ((traceTransportBasis A).vector w) :=
    (curveCechForms R A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A)).symm.injective hw
  rw [Submodule.Quotient.eq] at e
  obtain ⟨b,hb⟩ := e
  exact ⟨b,congrArg Subtype.val hb.symm⟩

#print axioms mixedBoundary
end Q484.CrystalFull
