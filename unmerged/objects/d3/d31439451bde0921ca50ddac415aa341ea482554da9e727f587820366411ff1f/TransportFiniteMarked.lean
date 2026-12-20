import Q484.CrystalFull.TransportFiniteTangent
import Q484.CrystalFull.JetModelRealTangent
import Q484.CrystalFull.JetModelSeriesChar
import Q484.CrystalFull.JetModelPullCount
namespace Q484.CrystalFull
open IsLocalRing Q484.Crystal Q484.Height WeierstrassCurve Matrix
variable {F K : Type} [NormedField F] [CharZero F] [IsUltrametricDist F] [CompleteSpace F]
    [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 4500000
set_option maxRecDepth 10000
private theorem markNorm (φ : F →+* K) (hφ : Isometry φ) (x : F) : ‖φ x‖ = ‖x‖ := by
  simpa using hφ.dist_eq x 0
noncomputable def markedBallMap (φ : F →+* K) (hφ : Isometry φ) :
    traceTransportBall F →+* traceTransportBall K :=
  (φ.comp (traceTransportBall F).subtype).codRestrict _ (fun z => by
    change ‖φ (z:F)‖ ≤ 1
    rw [markNorm φ hφ]
    exact z.property)
set_option Elab.async false
open scoped Classical in
def TransportMarkedAt (φ : F →+* K) (R : Subring K) [IsLocalRing R] (p : ℕ)
    (c d₀ : Fin 5 → R) (C D : Fin 5 → F) (u : F) (ev : PowerSeries R →+* K)
    (L : Matrix (Fin 2) (Fin 2) (PowerSeries F))
    (h : (((jetModelFive C D).c₄ * Polynomial.C (12:F)⁻¹)^3-27*((jetModelFive C D).c₆ * Polynomial.C (216:F)⁻¹)^2).eval 0 ≠ 0) : Prop :=
    let J₀ := jetModelFive c d₀
    let A := (jetModelFive C D).c₄ * Polynomial.C (12:F)⁻¹
    let B := (jetModelFive C D).c₆ * Polynomial.C (216:F)⁻¹
    let Ω := FractionRing (PowerSeries K)
    let ι := jetModelFracι K
    let E := (jetModelFive C D).map
      ((Polynomial.aeval (ι PowerSeries.X) : Polynomial K →ₐ[K] Ω).toRingHom.comp (Polynomial.mapRingHom φ))
    let E₀ := (jetModelFive C D).map ((Polynomial.evalRingHom 0).comp (Polynomial.mapRingHom φ))
    let E₁ := (jetModelFive C D).map ((Polynomial.evalRingHom (φ u)).comp (Polynomial.mapRingHom φ))
    let J' := J₀.map (Polynomial.aeval (PowerSeries.X : PowerSeries R) : Polynomial R →ₐ[R] PowerSeries R).toRingHom
    let W := J'.map (residue (PowerSeries R))
    let π := (residue (PowerSeries R)).comp (PowerSeries.C : R →+* PowerSeries R)
    let a₁ := Polynomial.aeval (PowerSeries.X : PowerSeries R) J₀.a₁
    let a₃ := Polynomial.aeval (PowerSeries.X : PowerSeries R) J₀.a₃
    let b₂ := Polynomial.aeval (PowerSeries.X : PowerSeries R) J₀.b₂
    ∀ n : ℕ, 0 < n → ¬ p ∣ n →
    ∃ (m : ℕ) (v₀ : killedBy n E₀.toAffine.Point ≃+ killedBy n W.toAffine.Point)
      (v₁ : killedBy n E₁.toAffine.Point ≃+ killedBy n W.toAffine.Point)
      (B₀ B₁ : W.toAffine.Point → K),
    JetModelSlopeLaw W E₀ v₀ B₀ ∧ JetModelSlopeLaw W E₁ v₁ B₁ ∧
    ∀ T : W.toAffine.Point, n • T = 0 → T ≠ 0 →
    ∃ x y d : PowerSeries R,
    (let z := jetLongNumerator a₁ a₃ b₂ x y d
     let a := jetStandardBase (σ:=Unit) φ A B h
     let X := jetLongSeries R.subtype (z 0)
     let Y := jetLongSeries R.subtype (z 1)
     let b := jetLongSeries R.subtype (z 2)
     let H := 6*X^2-a.c
     let J := !![Y,0; H,0; X,1]
     let D' := !![-4*a.β*X-2*a.α, a.β*b, a.β*Y;
       12*a.β*X*b-3*a.β*Y, -3*a.α-3*a.β*X, a.β*H; a.β*b, -a.l, a.β*X-a.α]
     let M := L.map (PowerSeries.map φ)
     Nonempty (JetMarkedSection K Ω (killedBy (n*m) W.toAffine.Point) X Y b a.c a.B a.α a.β) ∧
       (J * M).map PowerSeries.derivative = D' * (J * M)) ∧
    R.subtype (PowerSeries.constantCoeff x) = affineCoords E₀.toAffine (jetLabelPoint v₀ T) false ∧
    R.subtype (PowerSeries.constantCoeff y) = affineCoords E₀.toAffine (jetLabelPoint v₀ T) true ∧
    R.subtype (PowerSeries.constantCoeff d) = B₀ T-E₀.a₁/2 ∧
    ev x = affineCoords E₁.toAffine (jetLabelPoint v₁ T) false ∧
    ev y = affineCoords E₁.toAffine (jetLabelPoint v₁ T) true ∧ ev d = B₁ T-E₁.a₁/2

open scoped Classical in
theorem transportFiniteMarked (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    [FiniteDimensional ℚ_[p] F] (H : WeierstrassCurve (traceTransportBall F)) [H.IsElliptic]
    (d : Fin 5 → traceTransportBall F) (φ : F →+* K) (hφ : Isometry φ)
    (count : ∀ n : ℕ, ¬ p ∣ n → Nat.card {T :
      ((H.map (traceTransportBall F).subtype).map φ).toAffine.Point // n • T = 0} = n^2) :
    let R := traceTransportBall K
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
    ∀ u : F, ‖u‖ < 1 →
    ∃ conv : ∀ i j, L i j ∈ jetConvergent u,
    ∃ back : ∀ i j, L⁻¹ i j ∈ jetConvergent u,
      (jetEndpointMatrix u L conv).det = 1 ∧
      (∀ T, TransportLineEndpoint A B u T ↔ jetEndpointMatrix u L conv = T) ∧
      jetEndpointMatrix u L⁻¹ back = (jetEndpointMatrix u L conv)⁻¹ ∧
      (∀ ξ : Fin 2 → F, jetEndpointMatrix u L conv *ᵥ (jetEndpointMatrix u L⁻¹ back *ᵥ ξ) = ξ) ∧
    ∃ ev : PowerSeries R →+* K, ev PowerSeries.X = φ u ∧
    (∀ s : PowerSeries R, HasSum (fun n : ℕ => R.subtype (PowerSeries.coeff n s) * (φ u)^n) (ev s)) ∧
    TransportMarkedAt φ R p c d₀ C D u ev L h := by
  intro R i j c d₀ C D J₀ A B
  have given : TransportLineTangentData A B := transportFiniteTangent p H d
  let h := given.choose
  let L := given.choose_spec.choose
  have data := given.choose_spec.choose_spec
  have flow := data.2.1
  have all := data.2.2.2.2
  refine ⟨h,L,data.1,flow,data.2.2.1,?_⟩
  intro u hu
  obtain ⟨conv,back,hd,eq,hb,inc⟩ := all u hu
  have hu' : ‖φ u‖ < 1 := by rwa [markNorm φ hφ]
  obtain ⟨ev,ex,es⟩ := series_evaluation R.subtype (fun z => z.property) (φ u) hu'
  refine ⟨conv,back,hd,eq,hb,inc,ev,ex,es,?_⟩
  unfold TransportMarkedAt
  intro _ _ _ Ω ι E E₀ E₁ J' W π a₁ a₃ b₂ n hn prime
  have hπ : ‖(p:K)‖ = 1/(p:ℝ) := by
    rw [← map_natCast φ,markNorm φ hφ,← map_natCast (algebraMap ℚ_[p] F),
      norm_algebraMap,norm_one,mul_one,Padic.norm_p,one_div]
  letI := jetModelComplete_henselian K
  letI := jetModelSeriesChar hπ
  letI : ((jetModelFive c d₀).map (Polynomial.evalRingHom 0)).IsElliptic := by
    rw [jetModelFive_center]
    exact inferInstanceAs (H.map j).IsElliptic
  have co : E₀ = (H.map i).map φ := by
    have e (V : WeierstrassCurve (Polynomial F)) :
        V.map ((Polynomial.evalRingHom (φ 0)).comp (Polynomial.mapRingHom φ)) =
          (V.map (Polynomial.evalRingHom 0)).map φ := by
      ext1 <;> exact Polynomial.eval_map_apply φ 0
    have e' := e (jetModelFive C D)
    rw [map_zero,jetModelFive_center] at e'
    exact e'
  exact jetModelRealTangent φ R p (fun _ => Iff.rfl) (Fact.out : p.Prime)
    c d₀ C D rfl rfl (by change ∀ n : ℕ, ¬ p ∣ n → Nat.card {T : E₀.toAffine.Point // n • T = 0} = n^2
                         rw [co]; exact count) u hu' ev ex es n hn prime h L flow
#print axioms transportFiniteMarked
end Q484.CrystalFull
