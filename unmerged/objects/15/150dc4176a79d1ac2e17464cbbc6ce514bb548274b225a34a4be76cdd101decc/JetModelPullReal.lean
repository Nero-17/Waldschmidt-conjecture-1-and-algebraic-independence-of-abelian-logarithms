import Q484.CrystalFull.JetModelPullResults
import Q484.CrystalFull.JetModelPullCount
import Q484.CrystalFull.JetModelCountFrames
import Q484.CrystalFull.JetModelSharedFrames
import Q484.CrystalFull.JetManyFramesForty
namespace Q484.CrystalFull
open MvPowerSeries Matrix Q484.Crystal Q484.Smooth
variable {σ ι : Type*} {F : Type} [Field F] [NumberField F]
    {K R₀ : Type} [CommRing R₀] [IsDomain R₀] [CharZero R₀] [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [Fintype σ] [Fintype ι]

    {ℓ r : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] R₀] [Algebra ℤ_[ℓ] (traceTransportBall K)]
    [IsAdicComplete (Ideal.span {(ℓ:R₀)}) R₀]
    [IsAdicComplete (Ideal.span {(ℓ:MvPowerSeries (Fin 5) R₀)}) (MvPowerSeries (Fin 5) R₀)]
    [IsAdicComplete (Ideal.span {(ℓ:traceTransportBall K)}) (traceTransportBall K)]
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000 in
open scoped Classical in
theorem jetModelPullReal [IsAlgClosed K] {X : Type*} [Fintype X] [Nonempty X] (φ : F →+* K)
    (slot : ι → X) (ξi ξ₀ ξstar : ι → σ → Fin 2 → K)
    {k : Type*} [Field k] [Finite k] (π : R₀ →+* k)
    (ker : RingHom.ker π = Ideal.span {(ℓ:R₀)}) (card : Nat.card k = ℓ^r)
    (f : R₀ →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (inj : Function.Injective f)
    (hπ : ‖(ℓ:K)‖ = 1/(ℓ:ℝ))
    (L : WeierstrassCurve R₀)
    (E₀ : WeierstrassCurve F) (E : X → WeierstrassCurve F)
    {M : Type} [Field M] [Algebra F M] [IsAlgClosed M] [Algebra M ℂ]
    (exp : ℂ →+ ((E₀.toAffine.baseChange M).baseChange ℂ).Point) (Λ : ℤ × ℤ →+ ℂ)
    (onto : Function.Surjective exp) (injective : Function.Injective Λ)
    (kernel : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
    (hΔ : ‖φ E₀.Δ‖ = 1)
    (h₀ : ∀ k, ‖φ (jetModelCoeffs E₀ k)‖ ≤ 1)
    (near : ∀ t k, ‖φ (jetModelCoeffs (E t) k) - φ (jetModelCoeffs E₀ k)‖ < 1)
    (refClose : ∀ k, ‖φ (jetModelCoeffs E₀ k) - f (jetModelCoeffs L k)‖ < 1) :
    JetModelPullResults φ slot ξi ξ₀ ξstar π ker card f hf inj hπ L E₀ E hΔ h₀ near refClose := by
  unfold JetModelPullResults
  intro N i C
  letI : E₀.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (fun z => by
    rw [z,map_zero,norm_zero] at hΔ
    exact zero_ne_one hΔ)⟩
  have count : ∀ d : ℕ, ¬ ℓ ∣ d → Nat.card {T : (E₀.map φ).toAffine.Point // d • T = 0} = d^2 :=
    fun d hd => jetModelPullCount φ E₀ exp Λ onto injective kernel d
      (fun h => hd (h.symm ▸ dvd_zero ℓ))
  obtain ⟨u,hu,ρ,hr,hr',c,dir,eqC,all⟩ :=
    jetModelCountFrames (σ:=σ) (ι:=ι) φ N π ker card f hf inj hπ L E₀ E count hΔ h₀ near refClose
  refine ⟨u,hu,ρ,hr,hr',c,dir,eqC,?_⟩
  intro D A B
  let J := fun t => jetModelFive c (dir t)
  have hh : ∀ t : X, ∃ (h : (A t^3-27*B t^2).eval 0 ≠ 0)
      (U : F → (PowerSeries (traceTransportBall K) →+* K) → Matrix (Fin 2) (Fin 2) K),
      (IsUnit ((J t).Δ.eval 0) ∧ (A t^3-27*B t^2).map φ = (J t).Δ.map i ∧
      Polynomial.C (12:K) * (A t).map φ = (J t).c₄.map i ∧
      JetManyFrames (σ:=σ) φ (A t) (B t) h i ρ N U) ∧
      (
    let E := E t
    let d := dir t
    let D := jetModelSlope E₀ E u
    (φ ∘ D = i ∘ d) ∧
      (jetModelFive C D).map (Polynomial.evalRingHom 0) = E₀ ∧
      (jetModelFive C D).map (Polynomial.evalRingHom u) = E ∧
    let J := jetModelFive c d
    let a := fun k => i (c k) - f (jetModelCoeffs L k)
    let v := fun k => i (d k)
    let b₂ := Polynomial.aeval (PowerSeries.X : PowerSeries (traceTransportBall K)) J.b₂
    ∃ P W : Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 5) K),
    U = (fun u e =>
      traceGauge (-(i (PowerSeries.constantCoeff b₂)/12)) *
      P.map (traceTransportValue a) *
      (W.map (traceTransportValue (a+φ u•v)) * traceGauge (e b₂/12))) ∧
    JetModelAlgebraicLayer (σ:=σ) (I:=ι) φ (traceTransportBall K) ℓ c d C (jetModelSlope E₀ E u) ρ (ℓ:ℝ) N a v P W) := by
    intro t
    obtain ⟨eqD,hc,he,good,rest⟩ := all t
    letI := good
    obtain ⟨h,unit,disc,c4,V,hV,hm,P,W,hP,hW,pw,wp,dp,ev,fr,alg⟩ := rest
    exact ⟨h,_,⟨unit,disc,c4,fr⟩,eqD,hc,he,P,W,rfl,alg⟩
  let h := fun t => (hh t).choose
  let U := fun t => (hh t).choose_spec.choose
  have ok := fun t => (hh t).choose_spec.choose_spec
  refine ⟨h,U,fun t => (ok t).2,?_⟩
  letI := jetModelComplete_henselian K
  letI := jetModelSeriesChar hπ
  refine jetModelRealWindow φ (traceTransportBall K) ℓ (fun _ => Iff.rfl) (Fact.out : ℓ.Prime)
    slot c dir C D eqC (fun t => (all t).1)
    (fun t => jetModelInterpolate_elliptic φ E₀ c (dir t) eqC hΔ) ?_
    ρ hr' ξi ξ₀ ξstar U h ?_
  · intro t
    unfold C D
    rw [jetModelCenterCurve]
    exact count
  exact jetManyFrames_forty φ slot A B h i (fun x => x.property)
    ((norm_nonneg _).trans_lt hr) hr' (jetModelPrime ℓ)
    (fun t => (J t).Δ) (fun t => (J t).c₄)
    (fun t => (ok t).1.1) (fun t => (ok t).1.2.1) (fun t => (ok t).1.2.2.1)
    ξi ξ₀ ξstar U (fun t => (ok t).1.2.2.2)
#print axioms jetModelPullReal
end Q484.CrystalFull
