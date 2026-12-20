import Q484.Katz.Entry77JetPointPrices
import Q484.Katz.Entry77FullTailSections
import Q484.Katz.Entry77JetReadout

namespace Q484.Katz
open Q484.JointCrystal Q484.Height IsLocalRing WeierstrassCurve
open scoped Classical
open Q484.Crystal Q484.CrystalFull Q484.Smooth MvPowerSeries Matrix
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

def Entry77FullReadout {d : ℕ} {F K : Type} [Field F] [NumberField F] [NormedField K]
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
    ∀ n : ℕ, 0 < n → ¬ ℓ ∣ n →
    ∃ (v₀ : killedBy n U.toAffine.Point ≃+ killedBy n Z.toAffine.Point)
      (v₁ : killedBy n V.toAffine.Point ≃+ killedBy n Z.toAffine.Point)
      (B₀ B₁ : Z.toAffine.Point → K),
    JetModelSlopeLaw Z U v₀ B₀ ∧ JetModelSlopeLaw Z V v₁ B₁ ∧
    (∀ t : Z.toAffine.Point, n • t = 0 → t ≠ 0 → ∀ j : Fin 3,
      ‖jetSectionTriple U (jetLabelPoint v₀ t) (B₀ t) (RingHom.id K) j‖ ≤ 1 / ‖(12:K)‖) ∧
    ∀ T' : Fin 2 → Z.toAffine.Point, (∀ j, n • T' j = 0) → (∀ j, T' j ≠ 0) →
    ∀ (source : MvPolynomial Entry77Vars F) (J₀ : ℕ) (W L P A₀ C₁ : ℝ),
    let q := MvPolynomial.rename entry77JetRename source
    0 ≤ W → p ≤ (2:ℝ)^W → 0 < L → ‖φ u‖ / ρ ≤ (2:ℝ)^(-L) →
    0 ≤ A₀ → 0 ≤ C₁ → (∀ m ∈ source.support, ‖φ (source.coeff m)‖ ≤ (2:ℝ)^A₀) →
    ∀ (b₀ : ℕ), MvPolynomial.C (b₀ : F) * source ∈ jetIntegral _ (integralClosure ℤ F).toSubring →
    let D := q.totalDegree
    let R := A₀+C₁*((J₀:ℝ)+D)
    let H := ⌈(W*(E*(D+(J₀+1)+1) : ℕ) + 40*(P+R/40))/L⌉₊
    let den := r₀^(D+H*k)*(H.factorial*d₀^H)
    let cost := (H:ℝ)*Real.log ((H:ℝ)+2)+C₀*((D:ℝ)+H)
    let Q := fun m => jetManyTransport c A B (entry77Moving (F:=F) m) u H
    let poly := entry77Recombine q Q
    0 < den ∧ (q ≠ 0 → Real.log den ≤ cost) ∧
    (∀ ψ : F →+* ℂ, simplexMass (MvPolynomial.map ψ (MvPolynomial.C ((b₀*den:ℕ):F) * poly)) ≤
      simplexMass (MvPolynomial.map ψ (MvPolynomial.C (b₀:F)*q)) * Real.exp (2*cost)) ∧
    poly.totalDegree ≤ D+(D+H*k) ∧
    MvPolynomial.C ((b₀*den:ℕ) : F) * poly ∈ jetIntegral _ (integralClosure ℤ F).toSubring ∧
    (∀ m ∈ q.support, ∀ ψ : F →+* ℂ, Real.log (max 1 (simplexMass (MvPolynomial.map ψ (MvPolynomial.C (den : F) * Q m)))) ≤ 2*cost) ∧
    Entry77JetReadout φ Bp U V (fun j => jetLabelPoint v₀ (T' j)) (fun j => jetLabelPoint v₁ (T' j))
      (B₀ ∘ T') (B₁ ∘ T') (φ ((A ()).eval 0)) (φ ((A ()).eval u)) ξ₀ source poly J₀ P C₁

theorem entry77FullReadout {d : ℕ} {F K : Type} [Field F] [NumberField F] [NormedField K]
    [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [Algebra F K]
    (E₀ E₁ : WeierstrassCurve F) (Bp : Matrix (Fin 2) (Fin 2) K)
    (ξ₀ : Fin 2 → Fin d → Fin 2 → K) (p : ℝ)
    [IsAlgClosed K] (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization)
    (ℓ : ℕ) [Fact ℓ.Prime] (hπ : ‖(ℓ:K)‖ = (ℓ:ℝ)⁻¹)
    (good : ‖algebraMap F K E₀.Δ‖ = 1) (hp : 1 < p)
    (frames : Entry77Frames (σ:=Fin d) ‖ξ₀‖ E₀ (fun _ : Unit => E₁) (fun _ => Bp)) :
    Entry77FullReadout E₀ E₁ Bp ξ₀ p ℓ := by
  have tail := entry77FullTailSections E₀ E₁ Bp ξ₀ p lattice uniform ℓ hπ good
    (Entry77Frames.fullTailPath ξ₀ frames good hp).priced
  unfold Entry77FullReadout
  intro φ i c
  unfold Entry77FullTailSections at tail
  obtain ⟨u,hu,ρ,hr,hr',path,h,E,d₀,r₀,k,C₀,hd,hr₀,hC,e,ex,es,cs,dir,eqC,eqD,run⟩ := tail
  refine ⟨u,hu,ρ,hr,hr',path,?_⟩
  intro W₀ A B
  refine ⟨h,E,d₀,r₀,k,C₀,hd,hr₀,hC,e,ex,es,cs,dir,eqC,eqD,?_⟩
  intro J U V J' Z n hn prime
  obtain ⟨v₀,v₁,B₀,B₁,law₀,law₁,fix,get⟩ := run n hn prime
  refine ⟨v₀,v₁,B₀,B₁,law₀,law₁,fix,?_⟩
  intro T' ht nt source J₀ W L P A₀ C₁ q hW hw hL hl ha hc hq b₀ hb D R H den cost Q poly
  obtain ⟨hden,hlog,hmass,hdegree,hint,hparts,bound⟩ :=
    get T' ht nt q J₀ W L P A₀ C₁ hW hw hL hl ha hc (entry77JetRename_bound φ source hq) b₀ (entry77JetRename_integral source _ hb)
  refine ⟨hden,hlog,hmass,hdegree,hint,hparts,?_⟩
  exact entry77JetReadout φ Bp U V (fun j => jetLabelPoint v₀ (T' j)) (fun j => jetLabelPoint v₁ (T' j))
    (B₀ ∘ T') (B₁ ∘ T') (φ ((A ()).eval 0)) (φ ((A ()).eval u)) ξ₀ source poly J₀ P C₁ bound
#print axioms entry77FullReadout
end Q484.Katz
