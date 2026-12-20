import Q484.SignedFull.KatoTateBasisTransport29
import Q484.SignedFull.KatoPointContinuous30
namespace Q484.Signed
open WeierstrassCurve.Affine Q484.Height
local notation "Ω" => AlgebraicClosure ℚ
local notation "Γ₀" => (Ω ≃ₐ[ℚ] Ω)
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
theorem katoPointTransport30 (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve.Affine ℚ)
    [DecidableEq Ω] [TopologicalSpace (Point (W.baseChange Ω))]
    [DiscreteTopology (Point (W.baseChange Ω))]
    (basis : ∀ n : ℕ, killedBy (p ^ n) (Point (W.baseChange Ω)) ≃+ ZMod (p ^ n) × ZMod (p ^ n)) :
    letI := katoPointAction30 W
    let E := Point (W.baseChange Ω)
    let M := ↥(katoTateActual28 p E)
    let π := fun n => (katoTameActual27 p).comp (cyclotomicLayer p n).subtype
    ∃ (d : ∀ n, katoHOne22 (cyclotomicLayer p (n+1)) M →+ katoHOne22 (cyclotomicLayer p n) M)
      (u : ∀ n, katoHOne22 (π (n+1)).ker M →+ katoHOne22 (π n).ker M)
      (C : katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u →+ katoCompatible22 (A := fun n => katoHOne22 (cyclotomicLayer p n) M) d)
      (R : katoCompatible22 (A := fun n => katoHOne22 (cyclotomicLayer p n) M) d →+ katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u)
      (A : (ZMod p)ˣ → katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u →+ katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u),
      (∀ b, R (C b) = ∑ x : (ZMod p)ˣ, A x b) ∧
      (∀ b, C (R b) = Fintype.card (ZMod p)ˣ • b) ∧ katoTransportResult28 p R C A := by
  letI := katoPointAction30 W
  letI := katoPointContinuous30 W
  exact katoTateBasisTransport29 p (Point (W.baseChange Ω)) basis
#print axioms katoPointTransport30
end Q484.Signed
