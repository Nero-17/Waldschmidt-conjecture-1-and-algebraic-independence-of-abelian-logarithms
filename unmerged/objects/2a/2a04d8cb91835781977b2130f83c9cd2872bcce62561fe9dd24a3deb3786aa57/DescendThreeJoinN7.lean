import Q484.CrystalFull.DescendThreeEndN6
import Q484.CrystalFull.DescendThreeRatesN6
import Q484.CrystalFull.DescendThreeBoundN6
import Q484.CrystalFull.TransportFiniteMarked
import Q484.CrystalFull.JetSectionReceiving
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
set_option Elab.async false
open scoped Classical in
theorem descendThreeJoinN7 (φ : F →+* K) (R : Subring K) [IsLocalRing R] (p : ℕ)
    (c d₀ : Fin 5 → R) (C D : Fin 5 → F) (u : F) (ev : PowerSeries R →+* K)
    (L : Matrix (Fin 2) (Fin 2) (PowerSeries F))
    (h : (((jetModelFive C D).c₄ * Polynomial.C (12:F)⁻¹)^3-27*((jetModelFive C D).c₆ * Polynomial.C (216:F)⁻¹)^2).eval 0 ≠ 0)
    (eqC : φ ∘ C = R.subtype ∘ c) (eqD : φ ∘ D = R.subtype ∘ d₀)
    (ex : ev PowerSeries.X = φ u)
    (es : ∀ s : PowerSeries R, HasSum (fun n : ℕ => R.subtype (PowerSeries.coeff n s) * (φ u)^n) (ev s))
    (hi : ∀ a : R, ‖R.subtype a‖ ≤ 1) (hu : ‖φ u‖ < 1)
    (mark : TransportMarkedAt φ R p c d₀ C D u ev L h) :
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
       PowerSeries.derivative X = a.β*Y*b-2*a.β*X^2-2*a.α*X+4*a.k ∧
       PowerSeries.derivative Y = a.β*(6*X^2-a.c)*b-(3*a.α+3*a.β*X)*Y ∧
       PowerSeries.derivative b = (a.β*X-a.α)*b-a.l*Y ∧
       (J * M).map PowerSeries.derivative = D' * (J * M)) ∧
    R.subtype (PowerSeries.constantCoeff x) = affineCoords E₀.toAffine (jetLabelPoint v₀ T) false ∧
    R.subtype (PowerSeries.constantCoeff y) = affineCoords E₀.toAffine (jetLabelPoint v₀ T) true ∧
    R.subtype (PowerSeries.constantCoeff d) = B₀ T-E₀.a₁/2 ∧
    ev x = affineCoords E₁.toAffine (jetLabelPoint v₁ T) false ∧
    ev y = affineCoords E₁.toAffine (jetLabelPoint v₁ T) true ∧ ev d = B₁ T-E₁.a₁/2 ∧
    (fun a => ev (jetLongNumerator a₁ a₃ b₂ x y d a) / 12) =
      jetSectionTriple E₁ (jetLabelPoint v₁ T) (B₁ T) (RingHom.id K) ∧
    ∀ j, ‖jetSectionTriple E₁ (jetLabelPoint v₁ T) (B₁ T) (RingHom.id K) j‖ ≤ ‖(12 : K)⁻¹‖ := by
  intro J₀ A B Ω ι E E₀ E₁ J' W π a₁ a₃ b₂ n hn good
  obtain ⟨m,v₀,v₁,B₀,B₁,s₀,s₁,marks⟩ := descendThreeEndN6 φ R p c d₀ C D u ev L h eqC eqD ex es mark n hn good
  refine ⟨m,v₀,v₁,B₀,B₁,s₀,s₁,?_⟩
  intro T ht nt
  obtain ⟨x,y,d,⟨⟨q⟩,tangent⟩,hx,hy,hd,ex₁,ey₁,ed₁,readout⟩ := marks T ht nt
  refine ⟨x,y,d,?_,hx,hy,hd,ex₁,ey₁,ed₁,readout,?_⟩
  swap
  · intro j
    rw [← readout,jetLong_specialize]
    exact descendThreeBoundN6 R.subtype hi (φ u) hu ev es a₁ a₃ b₂ x y d j
  intro z a X Y b H J D' M
  letI : CharZero Ω := ⟨fun m n hmn => by
    apply Nat.cast_injective (R:=K)
    apply (algebraMap K Ω).injective
    simpa only [map_natCast] using hmn⟩
  obtain ⟨dx,dy,db⟩ := q.threeRatesN6 (k:=a.k) (l:=a.l) a.hk a.hl
  exact ⟨⟨q⟩,dx,dy,db,tangent⟩

open scoped Classical in
theorem descendFiniteThreeN6 (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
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
    DescendThreeAtN6 φ R p c d₀ C D u ev L h := by
  intro R i j c d₀ C D J₀ A B

  obtain ⟨h,L,h0,sys,det,all⟩ := transportFiniteMarked p H d φ hφ count
  refine ⟨h,L,h0,sys,det,?_⟩
  intro u hu
  obtain ⟨conv,back,edet,line,inv,v,ev,e0,sums,mark⟩ := all u hu
  exact ⟨conv,back,edet,line,inv,v,ev,e0,sums,descendThreeAtN6 φ R p c d₀ C D u ev L h mark⟩

#print axioms descendThreeJoinN7
end Q484.CrystalFull
