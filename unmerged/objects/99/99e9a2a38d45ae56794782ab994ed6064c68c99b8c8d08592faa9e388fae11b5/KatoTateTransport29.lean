import Q484.SignedFull.KatoActualTransport28
import Q484.SignedFull.KatoTateCompact28
namespace Q484.Signed
open Q484.Height
local notation "Ω" => AlgebraicClosure ℚ
local notation "Γ₀" => (Ω ≃ₐ[ℚ] Ω)
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
theorem katoTateTransport29 (p : ℕ) [Fact p.Prime] (E : Type)
    [AddCommGroup E] [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E]
    [∀ n : ℕ, Finite (killedBy (p ^ n) E)]
    [DistribMulAction Γ₀ (katoTateActual28 p E)]
    [ContinuousSMul Γ₀ (katoTateActual28 p E)] :
    let M := ↥(katoTateActual28 p E)
    let π := fun n => (katoTameActual27 p).comp (cyclotomicLayer p n).subtype
    ∃ (d : ∀ n, katoHOne22 (cyclotomicLayer p (n+1)) M →+ katoHOne22 (cyclotomicLayer p n) M)
      (u : ∀ n, katoHOne22 (π (n+1)).ker M →+ katoHOne22 (π n).ker M)
      (C : katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u →+ katoCompatible22 (A := fun n => katoHOne22 (cyclotomicLayer p n) M) d)
      (R : katoCompatible22 (A := fun n => katoHOne22 (cyclotomicLayer p n) M) d →+ katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u)
      (A : (ZMod p)ˣ → katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u →+ katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u),
      (∀ b, R (C b) = ∑ x : (ZMod p)ˣ, A x b) ∧
      (∀ b, C (R b) = Fintype.card (ZMod p)ˣ • b) ∧ katoTransportResult28 p R C A := by
  letI := katoTateCompact28 p E
  exact katoActualTransport28 p (katoTateActualSeparated28 p E)
#print axioms katoTateTransport29
end Q484.Signed
