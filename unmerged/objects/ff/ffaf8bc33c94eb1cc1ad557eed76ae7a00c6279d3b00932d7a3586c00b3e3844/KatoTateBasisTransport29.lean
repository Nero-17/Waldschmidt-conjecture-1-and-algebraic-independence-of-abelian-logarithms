import Q484.SignedFull.KatoTateTransport29
import Q484.SignedFull.KatoTateAction29
import Q484.SignedFull.KatoTateContinuous29
import Q484.SignedFull.KatoTateFinite29
import Q484.SignedFull.KatoActualTransport28
import Q484.SignedFull.KatoTateCompact28
namespace Q484.Signed
open Q484.Height
local notation "Ω" => AlgebraicClosure ℚ
local notation "Γ₀" => (Ω ≃ₐ[ℚ] Ω)
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
theorem katoTateBasisTransport29 (p : ℕ) [Fact p.Prime] (E : Type)
    [AddCommGroup E] [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E]
    [DistribMulAction Γ₀ E] [ContinuousSMul Γ₀ E]
    (basis : ∀ n : ℕ, killedBy (p ^ n) E ≃+ ZMod (p ^ n) × ZMod (p ^ n)) :
    let M := ↥(katoTateActual28 p E)
    let π := fun n => (katoTameActual27 p).comp (cyclotomicLayer p n).subtype
    ∃ (d : ∀ n, katoHOne22 (cyclotomicLayer p (n+1)) M →+ katoHOne22 (cyclotomicLayer p n) M)
      (u : ∀ n, katoHOne22 (π (n+1)).ker M →+ katoHOne22 (π n).ker M)
      (C : katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u →+ katoCompatible22 (A := fun n => katoHOne22 (cyclotomicLayer p n) M) d)
      (R : katoCompatible22 (A := fun n => katoHOne22 (cyclotomicLayer p n) M) d →+ katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u)
      (A : (ZMod p)ˣ → katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u →+ katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u),
      (∀ b, R (C b) = ∑ x : (ZMod p)ˣ, A x b) ∧
      (∀ b, C (R b) = Fintype.card (ZMod p)ˣ • b) ∧ katoTransportResult28 p R C A := by
  letI : ∀ n : ℕ, Finite (killedBy (p ^ n) E) := katoTateFinite29 p basis
  letI := katoTateContinuous29 p Γ₀ E (fun g t n => katoTateProj_smul29 p n g t)
  exact katoTateTransport29 p E
#print axioms katoTateBasisTransport29
end Q484.Signed
