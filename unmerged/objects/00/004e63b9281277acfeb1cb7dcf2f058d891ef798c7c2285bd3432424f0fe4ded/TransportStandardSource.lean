import Q484.CrystalFull.TransportStandardPD

namespace Q484.CrystalFull
open Q484.Crystal Polynomial KaehlerDifferential
universe u
set_option maxHeartbeats 5500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
variable {R : Type u} [CommRing R] {D₀ : Ideal R} {g : DividedPowers D₀}
    {N q : ℕ} {A W : WeierstrassCurve.Affine R} [A.IsElliptic] [W.IsElliptic]

def standardPDSource (P : TraceFrobAction g N A W q) (v w : R × R) : Prop :=
  let z := ((traceTransportBasis W).vector v).val
  let i := P.cover.l P.start
  let j := P.cover.r P.stop
  let ω := KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) z.1.2
  ∀ (K : Ideal (pdAffineIntersection A)) (d : DividedPowers K)
    (pos : 0 < N) (hs : (N : pdAffineIntersection A) = 0)
    (H : TraceChartSystem P.cover.both K d pos hs)
    (k : TraceFrobU D₀ A W q ⊕ TraceFrobV D₀ A W q)
    (F : (pdAffineIntersection A)[X]) (J : ℕ →₀ pdAffineIntersection A),
    K = D₀.map (algebraMap R (pdAffineIntersection A)) →
    g.IsDPMorphism d (algebraMap R (pdAffineIntersection A)) →
    traceTruncForm hs (H.atlas.path k) ω =
      AdjoinRoot.mk (X^N : (pdAffineIntersection A)[X]) F →
    J 0 = 0 → (∀ m : ℕ, J (m+1) = F.coeff m * (m.factorial : pdAffineIntersection A)) →
    let u := pdEvaluate d (H.atlas.ev k j (AdjoinRoot.root _)) J -
      pdEvaluate d (H.atlas.ev k i (AdjoinRoot.root _)) J
    ∃ b : A.CoordinateRing × pdInfinityRing A,
    ((P.cover.left.pull P.start z.1.1,P.cover.right.pull P.stop z.1.2),
      P.cover.both.f i z.2 - u) - ((traceTransportBasis A).vector w).val =
        kahlerTotalD R A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A) b

theorem standardPDSource.read (P : TraceFrobAction g N A W q) (v w : R × R) :
    standardPDSource P v w → standardPDRead P v w := by
  intro src
  obtain ⟨K,d,pos,hs,eK,eg,⟨H⟩⟩ := P.real.2.2
  let i := P.cover.l P.start
  let j := P.cover.r P.stop
  let ω := KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W)
    ((traceTransportBasis W).vector v).val.1.2
  obtain ⟨F,hF,hz,hc,_⟩ := H.integral_primitive i ω
  obtain ⟨b,hb⟩ := src K d pos hs H i F (pdIntegral 0 F) eK eg hF hz hc
  exact ⟨K,d,pos,hs,H,i,F,pdIntegral 0 F,_,b,eK,eg,hF,hz,hc,rfl,hb⟩

#print axioms standardPDSource.read
end Q484.CrystalFull
