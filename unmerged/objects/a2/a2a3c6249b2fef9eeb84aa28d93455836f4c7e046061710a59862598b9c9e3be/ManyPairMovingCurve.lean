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
#print axioms manyPairMovingCurve
end Q484.JointCrystal
