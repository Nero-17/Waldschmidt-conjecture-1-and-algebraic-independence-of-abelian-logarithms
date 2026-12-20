import Q484.CrystalFull.DescendThreeJoinN7
import Q484.CrystalFull.DescendThreeActualN6
import Q484.CrystalFull.TransportFiniteUniform
namespace Q484.CrystalFull
open Q484.JointCrystal IsLocalRing Q484.Crystal Q484.Height WeierstrassCurve Matrix
variable {F K : Type} [NormedField F] [CharZero F] [IsUltrametricDist F] [CompleteSpace F]
    [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 4500000
set_option maxRecDepth 10000
set_option Elab.async false
open scoped Classical in
def DescendThreeJoinedAtN7 (φ : F →+* K) (R : Subring K) [IsLocalRing R] (p : ℕ)
    (c d₀ : Fin 5 → R) (C D : Fin 5 → F) (u : F) (ev : PowerSeries R →+* K)
    (L : Matrix (Fin 2) (Fin 2) (PowerSeries F))
    (h : (((jetModelFive C D).c₄ * Polynomial.C (12:F)⁻¹)^3-27*((jetModelFive C D).c₆ * Polynomial.C (216:F)⁻¹)^2).eval 0 ≠ 0)
    : Prop :=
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
    ∀ j, ‖jetSectionTriple E₁ (jetLabelPoint v₁ T) (B₁ T) (RingHom.id K) j‖ ≤ ‖(12 : K)⁻¹‖

open scoped Classical in
theorem descendThreeCompleteN7 (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    [FiniteDimensional ℚ_[p] F] (H : WeierstrassCurve (traceTransportBall F)) [H.IsElliptic]
    (d : Fin 5 → traceTransportBall F) (φ : F →+* K) (hφ : Isometry φ)
    {M : Type} [Field M] [Algebra F M] [IsAlgClosed M] [Algebra M ℂ]
    (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization) :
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
    DescendThreeJoinedAtN7 φ R p c d₀ C D u ev L h := by
  let E := H.map (traceTransportBall F).subtype
  let W := (E.toAffine.baseChange M).baseChange ℂ
  letI : W.IsElliptic := by
    change ((E.map (algebraMap F M)).map (algebraMap M ℂ)).IsElliptic
    unfold E
    infer_instance
  obtain ⟨pp,h₂,h₃⟩ := lattice _ _ (entry75LongDiscriminant W)
  obtain ⟨π,surj,ker,_⟩ := entry75ShortCover uniform _ _ pp h₂ h₃
  obtain ⟨Λ,inj,periods,_⟩ := entry75OrientedPeriods pp
  let e := entry75ShortEquiv W
  have ker' : ∀ v, (e.symm.toAddMonoidHom.comp π) v = 0 ↔ ∃ z, Λ z = v := by
    intro v
    change e.symm (π v) = 0 ↔ v ∈ Set.range Λ
    rw [← map_zero e.symm,e.symm.injective.eq_iff,ker,periods]
    rfl
  intro R i j c d₀ C D J₀ A B
  obtain ⟨h,L,h0,sys,det,all⟩ := transportFiniteMarkedPeriods (M:=M) p H d φ hφ
    (e.symm.toAddMonoidHom.comp π) Λ (e.symm.surjective.comp surj) inj ker'
  refine ⟨h,L,h0,sys,det,?_⟩
  intro u hu
  obtain ⟨conv,back,edet,line,inv,v,ev,e0,sums,mark⟩ := all u hu
  have hn : ‖φ u‖ = ‖u‖ := by simpa using hφ.dist_eq u 0
  have hu' : ‖φ u‖ < 1 := hn.trans_lt hu
  exact ⟨conv,back,edet,line,inv,v,ev,e0,sums,
    descendThreeJoinN7 φ R p c d₀ C D u ev L h rfl rfl e0 sums (fun z => z.property) hu' mark⟩
#print axioms descendThreeCompleteN7
end Q484.CrystalFull
