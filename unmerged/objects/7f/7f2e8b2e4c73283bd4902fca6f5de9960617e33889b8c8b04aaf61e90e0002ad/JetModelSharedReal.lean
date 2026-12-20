import Q484.CrystalFull.JetModelRealResults
import Q484.CrystalFull.JetModelSharedFrames
import Q484.CrystalFull.JetManyFramesForty
namespace Q484.CrystalFull
open MvPowerSeries Matrix Q484.Crystal Q484.Smooth Q484.Height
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
theorem jetModelSharedReal [IsAlgClosed K] [Algebra K ℂ] {X : Type*} [Fintype X] [Nonempty X] (φ : F →+* K)
    (slot : ι → X) (ξi ξ₀ ξstar : ι → σ → Fin 2 → K)
    {k : Type*} [Field k] [Finite k] (π : R₀ →+* k)
    (ker : RingHom.ker π = Ideal.span {(ℓ:R₀)}) (card : Nat.card k = ℓ^r)
    (f : R₀ →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (inj : Function.Injective f)
    (hπ : ‖(ℓ:K)‖ = 1/(ℓ:ℝ))
    (L : WeierstrassCurve R₀)
    (E₀ : WeierstrassCurve F) (E : X → WeierstrassCurve F)
    (periods : let W := (E₀.map φ).toAffine
      ∃ (exp : ℂ →+ ((W.baseChange K).baseChange ℂ).Point) (Λ : ℤ × ℤ →+ ℂ),
        Function.Surjective exp ∧ Function.Injective Λ ∧ ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
    (hΔ : ‖φ E₀.Δ‖ = 1)
    (h₀ : ∀ k, ‖φ (jetModelCoeffs E₀ k)‖ ≤ 1)
    (near : ∀ t k, ‖φ (jetModelCoeffs (E t) k) - φ (jetModelCoeffs E₀ k)‖ < 1)
    (refClose : ∀ k, ‖φ (jetModelCoeffs E₀ k) - f (jetModelCoeffs L k)‖ < 1) :
    JetModelRealResults φ slot ξi ξ₀ ξstar π ker card f hf inj hπ L E₀ E periods hΔ h₀ near refClose := by
  unfold JetModelRealResults
  intro N i C
  have result := jetModelSharedForty φ slot ξi ξ₀ ξstar π ker card f hf inj hπ L E₀ E periods hΔ h₀ near refClose
  unfold JetModelSharedResults at result
  obtain ⟨u,hu,ρ,hr,hr',c,dir,eqC,h,U,all,win⟩ := result
  refine ⟨u,hu,ρ,hr,hr',c,dir,eqC,?_⟩
  intro D A B
  refine ⟨h,U,all,?_⟩
  letI := jetModelComplete_henselian K
  letI := jetModelSeriesChar hπ
  refine jetModelRealWindow φ (traceTransportBall K) ℓ (fun _ => Iff.rfl) (Fact.out : ℓ.Prime)
    slot c dir C D eqC (fun t => (all t).1)
    (fun t => jetModelInterpolate_elliptic φ E₀ c (dir t) eqC hΔ) ?_
    ρ hr' ξi ξ₀ ξstar U h win
  intro t d hd
  unfold C D
  rw [jetModelCenterCurve]
  let W := (E₀.map φ).toAffine
  obtain ⟨exp,Λ,onto,injective,kernel⟩ := periods
  have eq := torsionCountOfPeriods (L:=K) W exp Λ onto injective kernel d
    (fun h => hd (h.symm ▸ dvd_zero ℓ))
  have ew : W.baseChange K = W := by
    change W.map (algebraMap K K) = W
    exact WeierstrassCurve.map_id W
  rw [ew] at eq
  exact eq
#print axioms jetModelSharedReal
end Q484.CrystalFull
