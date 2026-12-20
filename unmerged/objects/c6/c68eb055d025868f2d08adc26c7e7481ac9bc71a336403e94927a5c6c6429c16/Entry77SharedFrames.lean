import Q484.CrystalFull.JetManyFramesShared
import Q484.CrystalFull.JetManyFramesFixedIntrinsic
namespace Q484.Katz
open Q484.CrystalFull
open MvPowerSeries Matrix Q484.Crystal
variable {σ ι : Type*} {F : Type} [Field F] [CharZero F]
    {K R₀ : Type} [CommRing R₀] [IsDomain R₀] [CharZero R₀] [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [Fintype σ] [Fintype ι]

    {ℓ r : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] R₀] [Algebra ℤ_[ℓ] (traceTransportBall K)]
    [IsAdicComplete (Ideal.span {(ℓ:R₀)}) R₀]
    [IsAdicComplete (Ideal.span {(ℓ:MvPowerSeries (Fin 5) R₀)}) (MvPowerSeries (Fin 5) R₀)]
    [IsAdicComplete (Ideal.span {(ℓ:traceTransportBall K)}) (traceTransportBall K)]
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 5500000 in
theorem entry77SharedFrames {X : Type*} [Finite X] (φ : F →+* K)
    (N : ℝ)
    {k : Type*} [Field k] [Finite k] (π : R₀ →+* k)
    (ker : RingHom.ker π = Ideal.span {(ℓ:R₀)}) (card : Nat.card k = ℓ^r)
    (f : R₀ →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (inj : Function.Injective f)
    (hπ : ‖(ℓ:K)‖ = 1/(ℓ:ℝ))
    (L : WeierstrassCurve R₀)
    (E₀ : WeierstrassCurve F) (E : X → WeierstrassCurve F)
    (hΔ : ‖φ E₀.Δ‖ = 1)
    (h₀ : ∀ k, ‖φ (jetModelCoeffs E₀ k)‖ ≤ 1)
    (near : ∀ t k, ‖φ (jetModelCoeffs (E t) k) - φ (jetModelCoeffs E₀ k)‖ < 1)
    (refClose : ∀ k, ‖φ (jetModelCoeffs E₀ k) - f (jetModelCoeffs L k)‖ < 1) :
    let i := (traceTransportBall K).subtype
    let C := jetModelCoeffs E₀
    ∃ u : F, u ≠ 0 ∧ ∃ ρ : ℝ, ‖φ u‖ < ρ ∧ ρ < 1 ∧
    ∃ (c : Fin 5 → traceTransportBall K) (dir : X → Fin 5 → traceTransportBall K),
    (φ ∘ C = i ∘ c) ∧ ∀ t : X,
    let E := E t
    let d := dir t
    let D := jetModelSlope E₀ E u
    (φ ∘ D = i ∘ d) ∧
      (jetModelFive C D).map (Polynomial.evalRingHom 0) = E₀ ∧
      (jetModelFive C D).map (Polynomial.evalRingHom u) = E ∧

    let A := (jetModelFive C D).c₄ * Polynomial.C (12:F)⁻¹
    let B := (jetModelFive C D).c₆ * Polynomial.C (216:F)⁻¹
    ∃ h : (A^3-27*B^2).eval 0 ≠ 0,
    ∃ M : F → (PowerSeries (traceTransportBall K) →+* K) → Matrix (Fin 2) (Fin 2) K,
    JetManyFrames (σ:=σ) φ A B h i ρ N M ∧
    ∀ (H H' : WeierstrassCurve (traceTransportBall K)), [H.IsElliptic] →
      (∀ j, i (jetModelCoeffs H j) = φ (C j)) →
      (∀ j, i (jetModelCoeffs H' j) = φ (jetModelCoeffs E j)) →
    ∀ e : PowerSeries (traceTransportBall K) →+* K, e PowerSeries.X = φ u →
      (∀ s, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ u)^n) (e s)) →
      (M u e).det = 1 ∧ TransportLineIntrinsic H H' (M u e)⁻¹ := by
  intro i C
  obtain ⟨u,hu,ρ,hr,hr',c,dir,eqC,allDir⟩ :=
    jetManyFrames_shared (σ:=σ) φ N π ker card f hf inj hπ L E₀ E hΔ h₀ near refClose
  refine ⟨u,hu,ρ,hr,hr',c,dir,eqC,?_⟩
  intro t E' d D
  obtain ⟨eqD,hc,he,good,h,V₀,_,_,P,W,hP,_,pw,_,dp,ev,frames⟩ := allDir t
  letI := good
  refine ⟨eqD,hc,he,h,_,frames,?_⟩
  intro H H' _ first last e ex es
  have start (j) : i (jetModelCoeffs H j) = i (c j) := (first j).trans (congrFun eqC j)
  have finish (j) : i (jetModelCoeffs H' j) = i (c j) + φ u * i (d j) := by
    rw [last, ← show φ (C j) = i (c j) from congrFun eqC j,
      ← show φ (D j) = i (d j) from congrFun eqD j, ← map_mul, ← map_add]
    congr 1
    dsimp only [C,D,jetModelSlope]
    field_simp
    <;> ring
  let a := fun j => i (c j) - f (jetModelCoeffs L j)
  let v := fun j => i (d j)
  have ha (j) : ‖a j‖ < 1 := by
    dsimp only [a]
    rw [← show φ (C j) = i (c j) from congrFun eqC j]
    exact refClose j
  have ht (j) : ‖(a + φ u • v) j‖ < 1 := by
    change ‖a j + φ u * i (d j)‖ < 1
    apply (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    rw [norm_mul]
    exact max_lt (ha j) ((mul_le_of_le_one_right (norm_nonneg _) (d j).property).trans_lt (hr.trans hr'))
  constructor
  · have hw := congrArg Matrix.det (ev _ ht).2.1
    rw [Matrix.det_mul,(ev _ ht).1,one_mul,Matrix.det_one] at hw
    simp only [Matrix.det_mul,trace_gauge_det,one_mul,mul_one]
    change (P.map (traceTransportValue a)).det * (W.map (traceTransportValue (a+φ u•v))).det = 1
    rw [(ev _ ha).1,hw,one_mul]
  · exact jetManyFrames_fixed_intrinsic (jetModelResidue π ker card).1
      (jetModelResidue π ker card).2 (jetModelNonunit f hf hπ)
      (jetModelSeriesNonunit (Fin 5) (jetModelNonunit f hf hπ)) (jetModelBallNonunit hπ)
      f hf inj (jetModelPrime ℓ) hπ L H H' i (fun x => x.property) c d (φ u) (hr.trans hr')
      e ex es start finish ha P W pw hP dp (fun t ht => ⟨(ev t ht).2.1,(ev t ht).2.2.1⟩)
#print axioms entry77SharedFrames
end Q484.Katz
