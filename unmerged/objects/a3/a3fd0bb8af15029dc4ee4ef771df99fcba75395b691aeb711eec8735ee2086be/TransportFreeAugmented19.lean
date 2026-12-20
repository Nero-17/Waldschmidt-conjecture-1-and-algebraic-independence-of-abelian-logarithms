import Q484.CrystalFull.TransportFreeEndpoint19
namespace Q484.CrystalFull
open Q484.Crystal Polynomial KaehlerDifferential
universe u
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
variable {R : Type u} [CommRing R] {D₀ : Ideal R} {g : DividedPowers D₀}
    {N q : ℕ} {A W : WeierstrassCurve.Affine R} [A.IsElliptic] [W.IsElliptic]

def standardFreeRead (P : TraceFrobAction g N A W q) (v w : R × R) : Prop :=
  let z := ((traceTransportBasis W).vector v).val
  let i := P.cover.l P.start
  let j := P.cover.r P.stop
  let ω := KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) z.1.2
  ∀ (K : Ideal (pdAffineIntersection A)) (d : DividedPowers K)
    (pos : 0 < N) (hs : (N : pdAffineIntersection A) = 0)
    (H : TraceChartSystem P.cover.both K d pos hs)
    (k : TraceFrobU D₀ A W q ⊕ TraceFrobV D₀ A W q),

    K = D₀.map (algebraMap R (pdAffineIntersection A)) →
    g.IsDPMorphism d (algebraMap R (pdAffineIntersection A)) →

    ∃ (eij : pdAffineIntersection A)
      (closed : kahlerTotalNext R A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A)
      ((P.cover.left.pull P.start z.1.1,P.cover.right.pull P.stop z.1.2),eij) = 0),
    (curveCechForms R A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A)).symm
      (Submodule.Quotient.mk ⟨((P.cover.left.pull P.start z.1.1,
        P.cover.right.pull P.stop z.1.2),eij),closed⟩) = (traceTransportBasis A).equiv w ∧
      ∃ t : DividedPowerAlgebra (pdAffineIntersection A) (pdAffineIntersection A),
        freeEval d _ (H.atlas.mem k i) t = P.cover.both.f i z.2 ∧
        freeEval d _ (H.atlas.mem k j) t = eij ∧
        (transportFreeDerivative (pdAffineIntersection A)).choose t +
          (transportMixedPullExists
            ((transportFreeDerivative (pdAffineIntersection A)).choose.restrictScalars R)
            (((freePath pos hs).restrictScalars R).comp (H.atlas.path k))).choose ω = 0

theorem standardFreeRead.read (P : TraceFrobAction g N A W q) (v w : R × R)
    (m : standardFreeRead P v w) : standardAugmentedRead P v w := by
  unfold standardAugmentedRead
  intro z i j ω K d pos hs H k hK hd
  obtain ⟨eij,hc,hw,t,hi,hj,closed⟩ := m K d pos hs H k hK hd
  obtain ⟨f,df,fi,fj⟩ := freeEndpointRead H k i j z.2 ω t eij hi hj closed
  obtain ⟨b,hb⟩ := mixedBoundary P v w eij hc hw
  exact ⟨f,b,df,fi,by rw [fj]; exact hb⟩
#print axioms standardFreeRead.read
end Q484.CrystalFull
