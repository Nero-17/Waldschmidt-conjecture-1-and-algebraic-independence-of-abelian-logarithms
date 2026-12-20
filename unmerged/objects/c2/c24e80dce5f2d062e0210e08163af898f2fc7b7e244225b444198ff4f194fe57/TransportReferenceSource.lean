import Q484.CrystalFull.TransportReferencePolynomials
import Q484.CrystalFull.TransportDoubleSource
namespace Q484.Crystal
universe u
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000
theorem TransportLiftDiagram.ofDoubleSource
    {R : Type u} [CommRing R] {I : Ideal R} {g : DividedPowers I}
    {W A : WeierstrassCurve.Affine R} [W.IsElliptic] [A.IsElliptic]
    {p n r : ℕ} [Fact p.Prime] (hpi : (p:R) ∈ I)
    (m' : R) (hm : I = Ideal.span {m'}) (hp : p.Prime) (hn : (p : R)^n = 0)
    (P : TraceFrobAction g (p^n) A W (p^r)) {D₁ D₂ : Matrix (Fin 2) (Fin 2) R}
    (data : TransportDoubleSource g n A W p r D₁ D₂) : TransportLiftDiagram P D₁ D₂ := by
  cases data with
  | mk aA bA cA dA habA hcdA aW bW cW dW habW hcdW al ar ah au av w iw jw realw
      aP aQ ha haA haW bP bQ hb hbA hbW cP cQ hc hcA hcW dP dQ hd hdA hdW left right =>
    exact TransportLiftDiagram.ofReferenceOpenPolynomials hpi m' hm hp hn P _ _
      aA bA cA dA habA hcdA aW bW cW dW habW hcdW al ar ah au av w iw jw realw
      aP aQ ha haA haW bP bQ hb hbA hbW cP cQ hc hcA hcW dP dQ hd hdA hdW rfl rfl left right
#print axioms TransportLiftDiagram.ofDoubleSource
end Q484.Crystal
