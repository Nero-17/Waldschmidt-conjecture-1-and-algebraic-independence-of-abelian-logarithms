import Q484.CrystalFull.TransportLineMarked
import Q484.CrystalFull.JetEndpointInverse
import Q484.CrystalFull.TransportIntrinsicDisk
namespace Q484.CrystalFull
open Q484.Crystal PowerSeries IsLocalRing Matrix
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 2000000
def TransportLineTangentData (A B : Polynomial K) : Prop :=
    ∃ h : (A^3-27*B^2).eval 0 ≠ 0,
    let r := jetStandardBase (σ:=Unit) (RingHom.id K) A B h
    ∃ L : Matrix (Fin 2) (Fin 2) (PowerSeries K),
      L.map constantCoeff = 1 ∧ L.map derivative = !![r.α,r.β;-r.k,-r.α] * L ∧ L.det = 1 ∧
      (∀ {Ω G : Type} [Field Ω] [CharZero Ω] [Algebra K Ω] [AddCommGroup G]
        {X Y b : PowerSeries K}, JetMarkedSection K Ω G X Y b r.c r.B r.α r.β →
        let H := 6*X^2-r.c
        let J := !![Y,0; H,0; X,1]
        let D := !![-4*r.β*X-2*r.α, r.β*b, r.β*Y;
          12*r.β*X*b-3*r.β*Y, -3*r.α-3*r.β*X, r.β*H; r.β*b, -r.l, r.β*X-r.α]
        (J * L).map derivative = D * (J * L)) ∧
      ∀ u : K, ‖u‖ < 1 → ∃ conv : ∀ i j, L i j ∈ jetConvergent u,
      ∃ back : ∀ i j, L⁻¹ i j ∈ jetConvergent u,
        (jetEndpointMatrix u L conv).det = 1 ∧
        (∀ T, TransportLineEndpoint A B u T ↔ jetEndpointMatrix u L conv = T) ∧
        jetEndpointMatrix u L⁻¹ back = (jetEndpointMatrix u L conv)⁻¹ ∧
        ∀ ξ : Fin 2 → K, jetEndpointMatrix u L conv *ᵥ (jetEndpointMatrix u L⁻¹ back *ᵥ ξ) = ξ

theorem transportLineTangentDisk (A B : Polynomial K)
    (line : ∀ u : K, ‖u‖ < 1 → ∃ T, TransportLineEndpoint A B u T) :
    TransportLineTangentData A B := by
  obtain ⟨h,L,init,flow,det,all⟩ := transportLineDisk A B line
  let r := jetStandardBase (σ:=Unit) (RingHom.id K) A B h
  refine ⟨h,L,init,flow,det,?_,?_⟩
  · intro Ω G _ _ _ _ X Y b q
    exact q.tangent r.hk r.hl L flow
  intro u hu
  obtain ⟨conv,hd,eq⟩ := all u hu
  obtain ⟨back,hb⟩ := jetEndpointInverse u L det conv
  refine ⟨conv,back,hd,eq,hb,?_⟩
  intro ξ
  rw [hb,mulVec_mulVec,jetShiftInverse u L conv flow init,one_mulVec]

local notation "Ball" => traceTransportBall K
theorem transportIntrinsicTangentDisk (H : WeierstrassCurve Ball) [H.IsElliptic] (d : Fin 5 → Ball)
    (all : ∀ (Z : WeierstrassCurve Ball) [Z.IsElliptic], Z.map (residue _) = H.map (residue _) →
      ∃ T, TransportLineIntrinsic H Z T) :
    let i := (traceTransportBall K).subtype
    let J := jetModelFive (i ∘ jetModelCoeffs H) (i ∘ d)
    TransportLineTangentData (J.c₄ * Polynomial.C (12 : K)⁻¹) (J.c₆ * Polynomial.C (216 : K)⁻¹) := by
  intro i J
  exact transportLineTangentDisk _ _ (transportIntrinsicDisk H d all)
#print axioms transportIntrinsicTangentDisk
end Q484.CrystalFull
