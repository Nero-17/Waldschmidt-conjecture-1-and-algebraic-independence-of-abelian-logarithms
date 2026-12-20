import Q484.Katz.Entry77FullFamily
import Q484.Katz.Entry77FullMassBound
namespace Q484.Katz
open Q484.JointCrystal Q484.Height IsLocalRing WeierstrassCurve
open scoped Classical
open Q484.Crystal Q484.CrystalFull Q484.Smooth MvPowerSeries Matrix
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

def Entry77FullPriced {d : ℕ} {F K : Type} [Field F] [NumberField F] [NormedField K]
    [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [Algebra F K]
    (E₀ E₁ : WeierstrassCurve F) (Bp : Matrix (Fin 2) (Fin 2) K)
    (ξ₀ : Fin 2 → Fin d → Fin 2 → K) (p : ℝ)
    (ℓ : ℕ) : Prop :=
    let φ := algebraMap F K
    let i := (traceTransportBall K).subtype
    let c := fun _ : Fin 2 => ()
    ∃ u : F, u ≠ 0 ∧ ∃ ρ : ℝ, ‖φ u‖ < ρ ∧ ρ < 1 ∧ Entry77IntegralPath (K:=K) E₀ E₁ u ∧
    let W₀ := jetModelFive (jetModelCoeffs E₀) (jetModelSlope E₀ E₁ u)
    let A := fun _ : Unit => W₀.c₄ * Polynomial.C (12:F)⁻¹
    let B := fun _ : Unit => W₀.c₆ * Polynomial.C (216:F)⁻¹
    ∃ h : (A ()^3-27*B ()^2).eval 0 ≠ 0,
    ∃ E d₀ r₀ k : ℕ, ∃ C₀ : ℝ, 0 < d₀ ∧ 0 < r₀ ∧ 0 ≤ C₀ ∧
    ∃ e : PowerSeries (traceTransportBall K) →+* K, e PowerSeries.X = φ u ∧
    (∀ s, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ u)^n) (e s)) ∧
    ∃ cs dir : Fin 5 → traceTransportBall K,
    φ ∘ jetModelCoeffs E₀ = i ∘ cs ∧ φ ∘ jetModelSlope E₀ E₁ u = i ∘ dir ∧
    let J := jetModelFive cs dir
    let U := W₀.map ((Polynomial.evalRingHom 0).comp (Polynomial.mapRingHom φ))
    let V := W₀.map ((Polynomial.evalRingHom (φ u)).comp (Polynomial.mapRingHom φ))
    let J' := J.map (Polynomial.aeval (PowerSeries.X : PowerSeries (traceTransportBall K)) :
      Polynomial (traceTransportBall K) →ₐ[traceTransportBall K] PowerSeries (traceTransportBall K)).toRingHom
    let Z := J'.map (residue (PowerSeries (traceTransportBall K)))
    ∀ n : ℕ, 2 ≤ n → ¬ ℓ ∣ n →
    ∃ (v₀ : killedBy n U.toAffine.Point ≃+ killedBy n Z.toAffine.Point)
      (v₁ : killedBy n V.toAffine.Point ≃+ killedBy n Z.toAffine.Point)
      (B₀ B₁ : Z.toAffine.Point → K),
    JetModelSlopeLaw Z U v₀ B₀ ∧ JetModelSlopeLaw Z V v₁ B₁ ∧
    (∀ t : Z.toAffine.Point, n • t = 0 → t ≠ 0 → ∀ j : Fin 3,
      ‖jetSectionTriple U (jetLabelPoint v₀ t) (B₀ t) (RingHom.id K) j‖ ≤ 1 / ‖(12:K)‖) ∧
    Nat.card (killedBy n Z.toAffine.Point) = n^2 ∧
    ∀ (I : Type) (source : I → MvPolynomial Entry77Vars F) (J₀ Dmax b₀ : ℕ)
      (W L P A₀ C₁ R₀ : ℝ),
    0 < b₀ → (∀ (ψ : F →+* ℂ) j, simplexMass (MvPolynomial.map ψ (source j)) ≤ R₀) →
    0 ≤ W → p ≤ (2:ℝ)^W → 0 < L → ‖φ u‖ / ρ ≤ (2:ℝ)^(-L) →
    0 ≤ A₀ → 0 ≤ C₁ → (∀ j m, m ∈ (source j).support → ‖φ ((source j).coeff m)‖ ≤ (2:ℝ)^A₀) →
    (∀ j, (source j).totalDegree ≤ Dmax) →
    (∀ j, MvPolynomial.C (b₀ : F) * source j ∈ jetIntegral _ (integralClosure ℤ F).toSubring) →
    let H := fun D : ℕ =>
      ⌈(W*(E*(D+(J₀+1)+1) : ℕ) + 40*(P+(A₀+C₁*((J₀:ℝ)+D))/40))/L⌉₊
    let den := fun D : ℕ => r₀^(D+H D*k)*((H D).factorial*d₀^(H D))
    let cost := fun D : ℕ => (H D:ℝ)*Real.log ((H D:ℝ)+2)+C₀*((D:ℝ)+H D)
    ∃ poly : I → MvPolynomial Entry77Vars F,
      (∀ j, (poly j).totalDegree ≤ Dmax+(Dmax+H Dmax*k)) ∧
      (∀ j, MvPolynomial.C ((b₀*den Dmax:ℕ) : F) * poly j ∈ jetIntegral _ (integralClosure ℤ F).toSubring) ∧
      (∀ (ψ : F →+* ℂ) j, simplexMass (MvPolynomial.map ψ (poly j)) ≤ R₀ * Real.exp (2*cost Dmax)) ∧
      ∀ T' : Fin 2 → Z.toAffine.Point, (∀ j, n • T' j = 0) → (∀ j, T' j ≠ 0) → ∀ j,
      Entry77JetReadout φ Bp U V (fun j => jetLabelPoint v₀ (T' j)) (fun j => jetLabelPoint v₁ (T' j))
      (B₀ ∘ T') (B₁ ∘ T') (φ ((A ()).eval 0)) (φ ((A ()).eval u)) ξ₀ (source j) (poly j) J₀ P C₁

theorem entry77FullPriced {d : ℕ} {F K : Type} [Field F] [NumberField F] [NormedField K]
    [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [Algebra F K]
    (E₀ E₁ : WeierstrassCurve F) (Bp : Matrix (Fin 2) (Fin 2) K)
    (ξ₀ : Fin 2 → Fin d → Fin 2 → K) (p : ℝ)
    [IsAlgClosed K] (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization)
    (ℓ : ℕ) [Fact ℓ.Prime] (hπ : ‖(ℓ:K)‖ = (ℓ:ℝ)⁻¹)
    (good : ‖algebraMap F K E₀.Δ‖ = 1) (hp : 1 < p)
    (frames : Entry77Frames (σ:=Fin d) ‖ξ₀‖ E₀ (fun _ : Unit => E₁) (fun _ => Bp)) :
    Entry77FullPriced E₀ E₁ Bp ξ₀ p ℓ := by
  have tail := entry77FullFamily E₀ E₁ Bp ξ₀ p lattice uniform ℓ hπ good hp frames
  unfold Entry77FullPriced
  intro φ i c
  unfold Entry77FullFamily at tail
  obtain ⟨u,hu,ρ,hr,hr',path,h,E,d₀,r₀,k,C₀,hd,hr₀,hC,e,ex,es,cs,dir,eqC,eqD,run⟩ := tail
  refine ⟨u,hu,ρ,hr,hr',path,?_⟩
  intro W₀ A B
  refine ⟨h,E,d₀,r₀,k,C₀,hd,hr₀,hC,e,ex,es,cs,dir,eqC,eqD,?_⟩
  intro J U V J' Z n hn prime
  obtain ⟨v₀,v₁,B₀,B₁,law₀,law₁,fix,card,get⟩ := run n hn prime
  refine ⟨v₀,v₁,B₀,B₁,law₀,law₁,fix,card,?_⟩
  intro I source J₀ Dmax b₀ W L P A₀ C₁ R₀ hb₀ hR hW hw hL hl ha hc hq hdeg hb H den cost
  obtain ⟨poly,deg,intg,mass,readout⟩ :=
    get I source J₀ Dmax b₀ W L P A₀ C₁ hW hw hL hl ha hc hq hdeg hb
  refine ⟨poly,deg,intg,?_,readout⟩
  intro ψ j
  have hm := mass j ψ
  change simplexMass (MvPolynomial.map ψ (MvPolynomial.C ((b₀*den Dmax:ℕ):F) * poly j)) ≤
    simplexMass (MvPolynomial.map ψ (MvPolynomial.C (b₀:F)*source j)) *
      Real.exp (2*cost Dmax) * (den Dmax:ℝ) at hm
  rw [entry77FullMassScale,entry77FullMassScale,Nat.cast_mul] at hm
  have hd' : 0 < den Dmax := by
    unfold den
    exact Nat.mul_pos (pow_pos hr₀ _) (Nat.mul_pos (Nat.factorial_pos _) (pow_pos hd _))
  apply le_of_mul_le_mul_left _ (show 0 < (b₀:ℝ) * (den Dmax:ℝ) by positivity)
  refine hm.trans ?_
  calc
    _ = (b₀:ℝ) * (den Dmax:ℝ) * (simplexMass (MvPolynomial.map ψ (source j)) * Real.exp (2*cost Dmax)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hR ψ j) (Real.exp_pos _).le) (by positivity)
#print axioms entry77FullPriced
end Q484.Katz
