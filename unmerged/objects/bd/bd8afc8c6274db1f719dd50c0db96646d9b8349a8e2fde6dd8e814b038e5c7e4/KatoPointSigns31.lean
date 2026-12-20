import Q484.SignedFull.KatoPointTransport30
import Q484.SignedFull.KatoTransportSigns30
import Q484.SignedFull.KatoPointBasis30
import Q484.SignedFull.KatoTateBasisTransport29
import Q484.SignedFull.KatoPointContinuous30
namespace Q484.Signed
open WeierstrassCurve.Affine Q484.Height
local notation "Ω" => AlgebraicClosure ℚ
local notation "Γ₀" => (Ω ≃ₐ[ℚ] Ω)
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
theorem katoPointSigns31 (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve.Affine ℚ)
    [Module.Finite ℤ W.Point] [Algebra Ω ℂ] [DecidableEq Ω] [TopologicalSpace (Point (W.baseChange Ω))]
    [DiscreteTopology (Point (W.baseChange Ω))]
    (betti : Q484.JointCrystal.CurveBetti W Ω) :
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
      (∀ b, C (R b) = Fintype.card (ZMod p)ˣ • b) ∧ katoTransportResult28 p R C A ∧ katoTransportSignsResult30 W p R C A := by
  intro E M π
  refine Exists.imp (fun d hd => ?_) (katoPointTransport30 p W (katoPointBasis30 p betti))
  refine Exists.imp (fun u hu => ?_) hd
  refine Exists.imp (fun C hC => ?_) hu
  refine Exists.imp (fun R hR => ?_) hC
  refine Exists.imp (fun A h => ?_) hR
  exact ⟨h.1,h.2.1,h.2.2,katoTransportSignsOfTrace30 W R C A h.1 h.2.1 h.2.2⟩
#print axioms katoPointSigns31
end Q484.Signed

