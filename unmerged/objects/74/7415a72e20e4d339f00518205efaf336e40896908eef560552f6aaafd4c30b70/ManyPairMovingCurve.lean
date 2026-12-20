import Q484.CrystalFull.JetModelSeriesEval
namespace Q484.JointCrystal
open Q484.CrystalFull PowerSeries
variable {L F K R : Type} [Field L] [Field F] [Algebra L F] [NormedField K] [CommRing R]
    (σ : F →+* K) (i : R →+* K) (c d : Fin 5 → R) (C D : Fin 5 → L)
    (eqC : σ.comp (algebraMap L F) ∘ C = i ∘ c)
    (eqD : σ.comp (algebraMap L F) ∘ D = i ∘ d)
set_option maxHeartbeats 2000000

theorem manyPairMovingCurveMap (u : L) :
    let φ := σ.comp (algebraMap L F)
    let W := (jetModelFive C D).map (Polynomial.evalRingHom u)
    let E := (jetModelFive C D).map ((Polynomial.evalRingHom (φ u)).comp (Polynomial.mapRingHom φ))
    (W.baseChange F).map σ = E ∧ W.map φ = E ∧
      σ (W.baseChange F).a₁ = E.a₁ ∧ σ (W.baseChange F).a₃ = E.a₃ ∧
      σ (W.baseChange F).b₂ = E.b₂ := by
  intro φ W E
  have h : W.map φ = E := by
    ext1 <;> simp [W,E,jetModelFive,WeierstrassCurve.map]
  have h' : (W.baseChange F).map σ = E := h
  refine ⟨h',h,congrArg WeierstrassCurve.a₁ h',congrArg WeierstrassCurve.a₃ h',?_⟩
  rw [← h',WeierstrassCurve.map_b₂]

include eqC eqD in
theorem manyPairMovingCurve (u : L) (e : PowerSeries R →+* K)
    (ex : e X = σ (algebraMap L F u))
    (es : ∀ s : PowerSeries R, HasSum (fun n : ℕ => i (coeff n s)*σ (algebraMap L F u)^n) (e s)) :
    let φ := σ.comp (algebraMap L F)
    let J := jetModelFive c d
    let W := (jetModelFive C D).map (Polynomial.evalRingHom u)
    let E := (jetModelFive C D).map ((Polynomial.evalRingHom (φ u)).comp (Polynomial.mapRingHom φ))
    (W.baseChange F).map σ = E ∧ W.map φ = E ∧
      σ (W.baseChange F).a₁ = E.a₁ ∧ σ (W.baseChange F).a₃ = E.a₃ ∧
      σ (W.baseChange F).b₂ = E.b₂ ∧
      e (Polynomial.aeval (X : PowerSeries R) J.a₁) = σ (W.baseChange F).a₁ ∧
      e (Polynomial.aeval (X : PowerSeries R) J.a₃) = σ (W.baseChange F).a₃ ∧
      e (Polynomial.aeval (X : PowerSeries R) J.b₂) = σ (W.baseChange F).b₂ := by
  intro φ J W E
  obtain ⟨h,h',ha,hc,hd⟩ := manyPairMovingCurveMap σ C D u
  obtain ⟨a,b,t⟩ := jetModelSeriesEval_five φ i c d C D eqC eqD u e ex es
  exact ⟨h,h',ha,hc,hd,a.trans ha.symm,b.trans hc.symm,t.trans hd.symm⟩
include eqC eqD in
theorem manyPairMovingCurveCenter :
    let e := i.comp constantCoeff
    let φ := σ.comp (algebraMap L F)
    let J := jetModelFive c d
    let W := (jetModelFive C D).map (Polynomial.evalRingHom 0)
    let E := (jetModelFive C D).map ((Polynomial.evalRingHom 0).comp (Polynomial.mapRingHom φ))
    (W.baseChange F).map σ = E ∧ W.map φ = E ∧
      σ (W.baseChange F).a₁ = E.a₁ ∧ σ (W.baseChange F).a₃ = E.a₃ ∧
      σ (W.baseChange F).b₂ = E.b₂ ∧
      e (Polynomial.aeval (X : PowerSeries R) J.a₁) = σ (W.baseChange F).a₁ ∧
      e (Polynomial.aeval (X : PowerSeries R) J.a₃) = σ (W.baseChange F).a₃ ∧
      e (Polynomial.aeval (X : PowerSeries R) J.b₂) = σ (W.baseChange F).b₂ := by
  intro e φ J W E
  obtain ⟨h,h',ha,hc,hd⟩ := manyPairMovingCurveMap σ C D 0
  rw [map_zero] at h h' ha hc hd
  obtain ⟨a,b,t⟩ := jetModelSeriesEval_five_center φ i c d C D eqC eqD
  exact ⟨h,h',ha,hc,hd,a.trans ha.symm,b.trans hc.symm,t.trans hd.symm⟩

theorem manyPairMovingCurveBase [Algebra L K] (τ : F →ₐ[L] K) (u : L) :
    let φ := τ.toRingHom.comp (algebraMap L F)
    let W := (jetModelFive C D).map (Polynomial.evalRingHom u)
    W.baseChange K = (jetModelFive C D).map
      ((Polynomial.evalRingHom (φ u)).comp (Polynomial.mapRingHom φ)) := by
  intro φ W
  have he : algebraMap L K = φ := RingHom.ext fun a => (τ.commutes a).symm
  change W.map (algebraMap L K) = _
  rw [he]
  exact (manyPairMovingCurveMap τ.toRingHom C D u).2.1
#print axioms manyPairMovingCurve
#print axioms manyPairMovingCurveCenter
#print axioms manyPairMovingCurveBase
end Q484.JointCrystal
