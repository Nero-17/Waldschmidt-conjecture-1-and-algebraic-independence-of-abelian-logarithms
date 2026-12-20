import Q484.CrystalFull.TransportFiniteTangent
import Q484.CrystalFull.TransportCechFinite
namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing PowerSeries Matrix Filter
set_option maxHeartbeats 5000000
noncomputable section
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option quotPrecheck false
local notation "Ball" => traceTransportBall K
local notation "emb" => (traceTransportBall K).subtype
def TransportIntrinsicTangent (H Z : WeierstrassCurve Ball) (S : Matrix (Fin 2) (Fin 2) K) : Prop :=
  ∀ d : Fin 5 → Ball,
  let J := jetModelFive (emb ∘ jetModelCoeffs H) (emb ∘ d)
  let A := J.c₄ * Polynomial.C (12 : K)⁻¹
  let B := J.c₆ * Polynomial.C (216 : K)⁻¹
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
      ∀ v : Ball, ‖(v:K)‖ < 1 → let u := (v:K); ∃ conv : ∀ i j, L i j ∈ jetConvergent u,
      ∃ back : ∀ i j, L⁻¹ i j ∈ jetConvergent u,
        (jetEndpointMatrix u L conv).det = 1 ∧
        (∀ T, TransportLineEndpoint A B u T ↔ jetEndpointMatrix u L conv = T) ∧
        jetEndpointMatrix u L⁻¹ back = (jetEndpointMatrix u L conv)⁻¹ ∧
        (∀ ξ : Fin 2 → K, jetEndpointMatrix u L conv *ᵥ (jetEndpointMatrix u L⁻¹ back *ᵥ ξ) = ξ) ∧
        ((∀ j, jetModelCoeffs Z j = jetModelCoeffs H j + v*d j) →
          jetEndpointMatrix u L conv = S ∧ jetEndpointMatrix u L⁻¹ back = S⁻¹ ∧
          ∀ ξ : Fin 2 → K, S *ᵥ (S⁻¹ *ᵥ ξ) = ξ)

theorem transportIntrinsicTangent (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] {H Z : WeierstrassCurve Ball} [H.IsElliptic]
    {S : Matrix (Fin 2) (Fin 2) K} (hs : TransportLineIntrinsic H Z S) :
    TransportIntrinsicTangent H Z S := by
  intro d J A B
  obtain ⟨h,L,init,flow,det,marked,all⟩ := transportFiniteTangent p H d
  refine ⟨h,L,init,flow,det,marked,?_⟩
  intro v hv u
  obtain ⟨conv,back,hd,eq,hb,vec⟩ := all u hv
  refine ⟨conv,back,hd,eq,hb,vec,?_⟩
  intro diff
  have e := (eq S).mp (hs v d hv diff)
  refine ⟨e,hb.trans (congrArg Inv.inv e),?_⟩
  intro ξ
  simpa only [hb,e] using vec ξ

theorem transportCechTangent (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K]
    (A B C D : WeierstrassCurve Ball) [A.IsElliptic] [B.IsElliptic] [C.IsElliptic] [D.IsElliptic]
    (ab : B.map (residue _) = A.map (residue _)) (cd : D.map (residue _) = C.map (residue _)) :
    letI := transport_ball_algebra p K
    letI := transportFiniteComplete (K:=K) p
    ∃ (r : ℕ), Nat.card (ResidueField Ball) = p^r ∧
    ∃ (hball : ¬ IsUnit (p:Ball)) (W Z : WeierstrassCurve Ball)
      (_ : W.IsElliptic) (_ : Z.IsElliptic),
      W.map (residue _) = A.map (residue _) ∧ Z.map (residue _) = C.map (residue _) ∧
    ∃ S T, TransportLineIntrinsic A B S ∧ TransportLineIntrinsic C D T ∧
      TransportIntrinsicTangent A B S ∧ TransportIntrinsicTangent C D T ∧
      (S⁻¹).det = 1 ∧ (T⁻¹).det = 1 ∧
      (∀ X, CrystalShortCompare p r A B W X ↔ X = S⁻¹) ∧
      (∀ Y, CrystalShortCompare p r C D Z Y ↔ Y = T⁻¹) ∧
    ∀ X Y : Matrix (Fin 2) (Fin 2) Ball,
    (∀ᶠ m : ℕ in atTop, ∀ n : ℕ, TransportCechCertificate p (r*m) A B C D W Z n X Y) →
    traceGauge (transportShortEntry D) * Y.map emb * traceGauge (-transportShortEntry B) * S =
      T * (traceGauge (transportShortEntry C) * X.map emb * traceGauge (-transportShortEntry A)) := by
  letI := transport_ball_algebra p K
  letI := transportFiniteComplete (K:=K) p
  obtain ⟨r,card,hball,W,Z,hW,hZ,hw,hz,S,T,hs,ht,ds,dt,cs,ct,funct⟩ :=
    transportCechFinite p A B C D ab cd
  exact ⟨r,card,hball,W,Z,hW,hZ,hw,hz,S,T,hs,ht,transportIntrinsicTangent p hs,
    transportIntrinsicTangent p ht,ds,dt,cs,ct,funct⟩
#print axioms transportCechTangent
end
end Q484.CrystalFull
