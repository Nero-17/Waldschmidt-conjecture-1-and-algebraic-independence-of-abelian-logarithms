import Q484.JointCrystal.ManyPairFixedFrames
import Q484.JointCrystal.ManyPairHorizontalPath
import Q484.CrystalFull.JetModelSharedResults
import Q484.CrystalFull.JetModelSharedFrames
import Q484.CrystalFull.JetManyFramesForty
namespace Q484.CrystalFull
open IsLocalRing MvPowerSeries Matrix Q484.Crystal Q484.Smooth
variable {σ ι : Type*} {F : Type} [Field F] [NumberField F]
    {K R₀ : Type} [CommRing R₀] [IsDomain R₀] [CharZero R₀] [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [Fintype σ] [Fintype ι]

    {ℓ r : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] R₀] [Algebra ℤ_[ℓ] (traceTransportBall K)]
    [IsAdicComplete (Ideal.span {(ℓ:R₀)}) R₀]
    [IsAdicComplete (Ideal.span {(ℓ:MvPowerSeries (Fin 5) R₀)}) (MvPowerSeries (Fin 5) R₀)]
    [IsAdicComplete (Ideal.span {(ℓ:traceTransportBall K)}) (traceTransportBall K)]
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 5500000 in
open scoped Classical in
def ManyPairFixedResults [IsAlgClosed K] [Algebra K ℂ] {S : Type} [Fintype S] (φ : F →+* K)
    (slot : ι → Option S) (ξi ξ₀ ξstar : ι → σ → Fin 2 → K)
    {k : Type*} [Field k] [Finite k] (π : R₀ →+* k)
    (ker : RingHom.ker π = Ideal.span {(ℓ:R₀)}) (card : Nat.card k = ℓ^r)
    (f : R₀ →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (inj : Function.Injective f)
    (hπ : ‖(ℓ:K)‖ = 1/(ℓ:ℝ))
    (L : WeierstrassCurve R₀)
    (E₀ : WeierstrassCurve F) (E : Option S → WeierstrassCurve F)
    (periods : let W := (E₀.map φ).toAffine
      ∃ (exp : ℂ →+ ((W.baseChange K).baseChange ℂ).Point) (Λ : ℤ × ℤ →+ ℂ),
        Function.Surjective exp ∧ Function.Injective Λ ∧ ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
    (hΔ : ‖φ E₀.Δ‖ = 1)
    (h₀ : ∀ k, ‖φ (jetModelCoeffs E₀ k)‖ ≤ 1)
    (u : F) (hu : u ≠ 0) (ρ : ℝ) (hr : ‖φ u‖ < ρ) (hr' : ρ < 1)
    (hd : ∀ t k, ‖φ (jetModelCoeffs (E t) k) - φ (jetModelCoeffs E₀ k)‖ ≤ ‖φ u‖)
    (refClose : ∀ k, ‖φ (jetModelCoeffs E₀ k) - f (jetModelCoeffs L k)‖ < 1) 
    [L.IsElliptic] (H : Option S → WeierstrassCurve (traceTransportBall K)) [∀ j, (H j).IsElliptic]
    (base : ∀ k, φ (jetModelCoeffs E₀ k) = (traceTransportBall K).subtype (jetModelCoeffs (H none) k))
    (ends : ∀ j k, φ (jetModelCoeffs (E j) k) = (traceTransportBall K).subtype (jetModelCoeffs (H j) k))
    (red : ∀ j, (H j).map (residue _) = L.map ((residue (traceTransportBall K)).comp (f.codRestrict (traceTransportBall K) hf)))
    (B₀ : S → Matrix (Fin 2) (Fin 2) K)
    (cmp : ∀ s, CrystalShortCompare ℓ r (H none) (H (some s))
      ((jetModelUniversal L).map (traceIntegralConstant f hf)) (B₀ s)) :
    Prop :=
    let N : ℝ := max (max ‖ξi‖ ‖ξ₀‖) ‖ξstar‖
    let i := (traceTransportBall K).subtype
    let C := jetModelCoeffs E₀
    ∃ (c : Fin 5 → traceTransportBall K) (dir : Option S → Fin 5 → traceTransportBall K),
    (φ ∘ C = i ∘ c) ∧
    let D := fun t : Option S => jetModelSlope E₀ (E t) u
    let A := fun t : Option S => (jetModelFive C (D t)).c₄ * Polynomial.C (12:F)⁻¹
    let B := fun t : Option S => (jetModelFive C (D t)).c₆ * Polynomial.C (216:F)⁻¹
    ∃ h : ∀ s, (A s^3-27*B s^2).eval 0 ≠ 0,
    ∃ U : Option S → F → (PowerSeries (traceTransportBall K) →+* K) → Matrix (Fin 2) (Fin 2) K,
    (∀ t : Option S,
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
    U t = (fun u e =>
      traceGauge (-(i (PowerSeries.constantCoeff b₂)/12)) *
      P.map (traceTransportValue a) *
      (W.map (traceTransportValue (a+φ u•v)) * traceGauge (e b₂/12))) ∧
    JetModelAlgebraicLayer (σ:=σ) (I:=ι) φ (traceTransportBall K) ℓ c d C (jetModelSlope E₀ E u) ρ (ℓ:ℝ) N a v P W) ∧
    JetModelFortyWindow φ slot A B h i ρ (ℓ:ℝ) ξi ξ₀ ξstar U ∧
    ∀ e : PowerSeries (traceTransportBall K) →+* K,
      (∀ b, HasSum (fun n : ℕ => (traceTransportBall K).subtype (PowerSeries.coeff n b) * (φ u)^n) (e b)) →
      ∀ j : Option S, U j u e = j.elim 1 B₀

set_option maxHeartbeats 5500000 in
open scoped Classical in
theorem manyPairFixedForty [IsAlgClosed K] [Algebra K ℂ] {S : Type} [Fintype S] (φ : F →+* K)
    (slot : ι → Option S) (ξi ξ₀ ξstar : ι → σ → Fin 2 → K)
    {k : Type*} [Field k] [Finite k] (π : R₀ →+* k)
    (ker : RingHom.ker π = Ideal.span {(ℓ:R₀)}) (card : Nat.card k = ℓ^r)
    (f : R₀ →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (inj : Function.Injective f)
    (hπ : ‖(ℓ:K)‖ = 1/(ℓ:ℝ))
    (L : WeierstrassCurve R₀)
    (E₀ : WeierstrassCurve F) (E : Option S → WeierstrassCurve F)
    (periods : let W := (E₀.map φ).toAffine
      ∃ (exp : ℂ →+ ((W.baseChange K).baseChange ℂ).Point) (Λ : ℤ × ℤ →+ ℂ),
        Function.Surjective exp ∧ Function.Injective Λ ∧ ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
    (hΔ : ‖φ E₀.Δ‖ = 1)
    (h₀ : ∀ k, ‖φ (jetModelCoeffs E₀ k)‖ ≤ 1)
    (u : F) (hu : u ≠ 0) (ρ : ℝ) (hr : ‖φ u‖ < ρ) (hr' : ρ < 1)
    (hd : ∀ t k, ‖φ (jetModelCoeffs (E t) k) - φ (jetModelCoeffs E₀ k)‖ ≤ ‖φ u‖)
    (refClose : ∀ k, ‖φ (jetModelCoeffs E₀ k) - f (jetModelCoeffs L k)‖ < 1) 
    [L.IsElliptic] (H : Option S → WeierstrassCurve (traceTransportBall K)) [∀ j, (H j).IsElliptic]
    (base : ∀ k, φ (jetModelCoeffs E₀ k) = (traceTransportBall K).subtype (jetModelCoeffs (H none) k))
    (ends : ∀ j k, φ (jetModelCoeffs (E j) k) = (traceTransportBall K).subtype (jetModelCoeffs (H j) k))
    (red : ∀ j, (H j).map (residue _) = L.map ((residue (traceTransportBall K)).comp (f.codRestrict (traceTransportBall K) hf)))
    (B₀ : S → Matrix (Fin 2) (Fin 2) K)
    (cmp : ∀ s, CrystalShortCompare ℓ r (H none) (H (some s))
      ((jetModelUniversal L).map (traceIntegralConstant f hf)) (B₀ s)) :
    ManyPairFixedResults φ slot ξi ξ₀ ξstar π ker card f hf inj hπ L E₀ E periods hΔ h₀ u hu ρ hr hr' hd refClose H base ends red B₀ cmp := by
  unfold ManyPairFixedResults
  intro N i C
  obtain ⟨c,dir,eqC,all⟩ :=
    manyPairFixedFrames (σ:=σ) (ι:=ι) φ N π ker card f hf inj hπ L E₀ E periods hΔ h₀ u hu ρ hr hr' hd refClose
  refine ⟨c,dir,eqC,?_⟩
  intro D A B
  let J := fun t => jetModelFive c (dir t)
  have hh : ∀ t : Option S, ∃ (h : (A t^3-27*B t^2).eval 0 ≠ 0)
      (U : F → (PowerSeries (traceTransportBall K) →+* K) → Matrix (Fin 2) (Fin 2) K),
      (IsUnit ((J t).Δ.eval 0) ∧ (A t^3-27*B t^2).map φ = (J t).Δ.map i ∧
      Polynomial.C (12:K) * (A t).map φ = (J t).c₄.map i ∧
      JetManyFrames (σ:=σ) φ (A t) (B t) h i ρ N U) ∧
      (∀ e : PowerSeries (traceTransportBall K) →+* K,
        (∀ b, HasSum (fun n : ℕ => (traceTransportBall K).subtype (PowerSeries.coeff n b) * (φ u)^n) (e b)) →
        U u e = t.elim 1 B₀) ∧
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

    obtain ⟨h,unit,disc,c4,V,hV,hm,P,W,hP,hW,pw,wp,dp,ev,fr,alg⟩ := rest
    refine ⟨h,_,⟨unit,disc,c4,fr⟩,?_,eqD,hc,he,P,W,rfl,alg⟩
    intro e es
    have small := hr.trans hr'
    let z : traceTransportBall K := ⟨φ u,small.le⟩
    have diff (k : Fin 5) : jetModelCoeffs (H t) k = jetModelCoeffs (H none) k + z * dir t k := by
      apply Subtype.ext
      change i _ = i (_ + _)
      rw [map_add,map_mul,← ends,← base,← show φ (jetModelSlope E₀ (E t) u k) = i (dir t k) from congrFun eqD k]
      change _ = _ + φ u * _
      rw [jetModelSlope,map_div₀,map_sub,mul_div_cancel₀ _ (show φ u ≠ 0 from (map_ne_zero_iff φ φ.injective).mpr hu)]
      abel
    have ce : c = jetModelCoeffs (H none) := by
      funext k
      exact Subtype.ext ((congrFun eqC k).symm.trans (base k))
    have close (k) : ‖i (jetModelCoeffs (H none) k) - f (jetModelCoeffs L k)‖ < 1 := by
      rw [← base]; exact refClose k
    have compare : (H t = H none ∧ t.elim (1 : Matrix (Fin 2) (Fin 2) K) B₀ = 1) ∨
        CrystalShortCompare ℓ r (H none) (H t)
          ((jetModelUniversal L).map (traceIntegralConstant f hf)) (t.elim 1 B₀) := by
      cases t with
      | none => exact Or.inl ⟨rfl,rfl⟩
      | some s => exact Or.inr (cmp s)
    rw [ce]
    exact manyPairHorizontalPath (jetModelResidue π ker card).1 (jetModelResidue π ker card).2
      (jetModelNonunit f hf hπ) (jetModelSeriesNonunit (Fin 5) (jetModelNonunit f hf hπ))
      (jetModelBallNonunit hπ) f hf inj (jetModelPrime ℓ) hπ L (H none) (H t)
      (red none) (red t) z (dir t) small diff close e es P W pw hP
      (fun x hx => ⟨(ev x hx).2.1,(ev x hx).2.2.1⟩) dp _ compare
  let h := fun t => (hh t).choose
  let U := fun t => (hh t).choose_spec.choose
  have ok := fun t => (hh t).choose_spec.choose_spec
  refine ⟨h,U,fun t => (ok t).2.2,?_,fun e es t => (ok t).2.1 e es⟩
  exact jetManyFrames_forty φ slot A B h i (fun x => x.property)
    ((norm_nonneg _).trans_lt hr) hr' (jetModelPrime ℓ)
    (fun t => (J t).Δ) (fun t => (J t).c₄)
    (fun t => (ok t).1.1) (fun t => (ok t).1.2.1) (fun t => (ok t).1.2.2.1)
    ξi ξ₀ ξstar U (fun t => (ok t).1.2.2.2)
#print axioms manyPairFixedForty
end Q484.CrystalFull


