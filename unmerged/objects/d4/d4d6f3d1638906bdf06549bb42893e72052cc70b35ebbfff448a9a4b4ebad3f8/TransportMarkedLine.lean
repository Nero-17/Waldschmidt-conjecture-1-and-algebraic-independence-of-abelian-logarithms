import Q484.CrystalFull.TransportFiniteUniform
import Q484.CrystalFull.TransportCechTangent
import Q484.JointCrystal.Entry75ReferencePresentation
import Q484.CrystalFull.TransportFiniteLocalField
namespace Q484.CrystalFull
open Q484.JointCrystal IsLocalRing Q484.Crystal Q484.Height WeierstrassCurve Matrix
variable {F : Type} [NormedField F] [CharZero F] [IsUltrametricDist F] [CompleteSpace F]

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 4500000
set_option maxRecDepth 10000
open scoped Classical in
def TransportMarkedLine (p : ℕ) [Fact p.Prime] (φ : F →+* ℂ_[p]) (hφ : Isometry φ)
    (H Z : WeierstrassCurve (traceTransportBall F)) (S : Matrix (Fin 2) (Fin 2) F) : Prop :=
    ∀ d : Fin 5 → traceTransportBall F,
    let R := traceTransportBall ℂ_[p]
    let i := (traceTransportBall F).subtype
    let j := markedBallMap φ hφ
    let c := j ∘ jetModelCoeffs H
    let d₀ := j ∘ d
    let C := i ∘ jetModelCoeffs H
    let D := i ∘ d
    let J₀ := jetModelFive c d₀
    let A := (jetModelFive C D).c₄ * Polynomial.C (12:F)⁻¹
    let B := (jetModelFive C D).c₆ * Polynomial.C (216:F)⁻¹
    ∃ h : (A^3-27*B^2).eval 0 ≠ 0,
    ∃ L : Matrix (Fin 2) (Fin 2) (PowerSeries F),
    let r := jetStandardBase (σ:=Unit) (RingHom.id F) A B h
    L.map PowerSeries.constantCoeff = 1 ∧
    L.map PowerSeries.derivative = !![r.α,r.β;-r.k,-r.α] * L ∧ L.det = 1 ∧
      (∀ {Ω G : Type} [Field Ω] [CharZero Ω] [Algebra F Ω] [AddCommGroup G]
        {X Y b : PowerSeries F}, JetMarkedSection F Ω G X Y b r.c r.B r.α r.β →
        let H := 6*X^2-r.c
        let J := !![Y,0; H,0; X,1]
        let D := !![-4*r.β*X-2*r.α, r.β*b, r.β*Y;
          12*r.β*X*b-3*r.β*Y, -3*r.α-3*r.β*X, r.β*H; r.β*b, -r.l, r.β*X-r.α]
        (J * L).map PowerSeries.derivative = D * (J * L)) ∧
    ∀ u : F, ∀ hu : ‖u‖ < 1,
    ∃ conv : ∀ i j, L i j ∈ jetConvergent u,
    ∃ back : ∀ i j, L⁻¹ i j ∈ jetConvergent u,
      (jetEndpointMatrix u L conv).det = 1 ∧
      (∀ T, TransportLineEndpoint A B u T ↔ jetEndpointMatrix u L conv = T) ∧
      jetEndpointMatrix u L⁻¹ back = (jetEndpointMatrix u L conv)⁻¹ ∧
      (∀ ξ : Fin 2 → F, jetEndpointMatrix u L conv *ᵥ (jetEndpointMatrix u L⁻¹ back *ᵥ ξ) = ξ) ∧
      ((∀ j, jetModelCoeffs Z j = jetModelCoeffs H j + (⟨u,hu.le⟩ : traceTransportBall F)*d j) →
        jetEndpointMatrix u L conv = S ∧ jetEndpointMatrix u L⁻¹ back = S⁻¹) ∧
    ∃ ev : PowerSeries R →+* ℂ_[p], ev PowerSeries.X = φ u ∧
    (∀ s : PowerSeries R, HasSum (fun n : ℕ => R.subtype (PowerSeries.coeff n s) * (φ u)^n) (ev s)) ∧
    TransportMarkedAt φ R p c d₀ C D u ev L h

open scoped Classical in
theorem transportMarkedLine (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    [FiniteDimensional ℚ_[p] F] (φ : F →+* ℂ_[p]) (hφ : Isometry φ)
    (H Z : WeierstrassCurve (traceTransportBall F)) [H.IsElliptic]
    {S : Matrix (Fin 2) (Fin 2) F} (hs : TransportLineIntrinsic H Z S)
    (τ : F →+* ℂ)
    (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization) :
    TransportMarkedLine p φ hφ H Z S := by
  letI : Algebra F ℂ := τ.toAlgebra
  intro d
  let E := H.map (traceTransportBall F).subtype
  let W := (E.toAffine.baseChange ℂ).baseChange ℂ
  letI : W.IsElliptic := by
    change ((E.map (algebraMap F ℂ)).map (algebraMap ℂ ℂ)).IsElliptic
    unfold E
    infer_instance
  obtain ⟨pp,h₂,h₃⟩ := lattice _ _ (entry75LongDiscriminant W)
  obtain ⟨π,surj,ker,_⟩ := entry75ShortCover uniform _ _ pp h₂ h₃
  obtain ⟨Λ,inj,periods,_⟩ := entry75OrientedPeriods pp
  let e := entry75ShortEquiv W
  have per := transportFiniteMarkedPeriods (M:=ℂ) p H d φ hφ (e.symm.toAddMonoidHom.comp π) Λ
    (e.symm.surjective.comp surj) inj (by
    intro v
    change e.symm (π v) = 0 ↔ v ∈ Set.range Λ
    rw [← map_zero e.symm,e.symm.injective.eq_iff,ker,periods]
    rfl)
  obtain ⟨h,L,init,flow,det,ev⟩ := per
  refine ⟨h,L,init,flow,det,?_,?_⟩
  · intro Ω G _ _ _ _ X Y b q
    exact q.tangent (jetStandardBase (σ:=Unit) (RingHom.id F) _ _ h).hk (jetStandardBase (σ:=Unit) (RingHom.id F) _ _ h).hl L flow
  intro u hu
  obtain ⟨conv,back,hd,eq,hb,vec,rest⟩ := ev u hu
  refine ⟨conv,back,hd,eq,hb,vec,?_,rest⟩
  intro diff
  have eS := (eq S).mp (hs ⟨u,hu.le⟩ d hu diff)
  exact ⟨eS,hb.trans (congrArg Inv.inv eS)⟩
#print axioms transportMarkedLine
end Q484.CrystalFull

