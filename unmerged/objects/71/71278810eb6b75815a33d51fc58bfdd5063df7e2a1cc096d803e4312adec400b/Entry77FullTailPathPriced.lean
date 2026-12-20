import Q484.Katz.Entry77RecombineClear
import Q484.Katz.Entry77RecombineBound
import Q484.Katz.Entry77RecombineIntegral
import Q484.Katz.Entry77FullTailPathMoving
namespace Q484.Katz
open Q484.Crystal Q484.CrystalFull Q484.Smooth MvPowerSeries Matrix
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

def Entry77FullTailPathPriced {σ F K : Type} [Field F] [NumberField F] [NormedField K]
    [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [Algebra F K] [Fintype σ]
    (E₀ E₁ : WeierstrassCurve F) (Bp : Matrix (Fin 2) (Fin 2) K)
    (ξ₀ : Fin 2 → σ → Fin 2 → K) (p : ℝ) : Prop :=
    let φ := algebraMap F K
    let i := (traceTransportBall K).subtype
    let c := fun _ : Fin 2 => ()
    ∃ u : F, u ≠ 0 ∧ ∃ ρ : ℝ, ‖φ u‖ < ρ ∧ ρ < 1 ∧ Entry77IntegralPath (K:=K) E₀ E₁ u ∧
    let W₀ := jetModelFive (jetModelCoeffs E₀) (jetModelSlope E₀ E₁ u)
    let A := fun _ : Unit => W₀.c₄ * Polynomial.C (12:F)⁻¹
    let B := fun _ : Unit => W₀.c₆ * Polynomial.C (216:F)⁻¹
    ∃ h : (A ()^3-27*B ()^2).eval 0 ≠ 0,
    let r := fun s => jetStandardBase (σ := σ) φ (A s) (B s) h
    ∃ E d₀ r₀ k : ℕ, ∃ C₀ : ℝ, 0 < d₀ ∧ 0 < r₀ ∧ 0 ≤ C₀ ∧
    ∃ e : PowerSeries (traceTransportBall K) →+* K, e PowerSeries.X = φ u ∧
    (∀ s, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ u)^n) (e s)) ∧
    ∀ (Ω G : (Fin 2) → Type) [∀ j, Field (Ω j)] [∀ j, CharZero (Ω j)] [∀ j, Algebra K (Ω j)] [∀ j, AddCommGroup (G j)]
    (a₁ a₃ b₂ : Unit → PowerSeries (traceTransportBall K)) (x y b : (Fin 2) → PowerSeries (traceTransportBall K))

    (mark : ∀ j, let z := jetLongNumerator (a₁ (c j)) (a₃ (c j)) (b₂ (c j)) (x j) (y j) (b j); Nonempty (JetMarkedSection K (Ω j) (G j) (jetLongSeries i (z 0))
      (jetLongSeries i (z 1)) (jetLongSeries i (z 2)) (r (c j)).c (r (c j)).B (r (c j)).α (r (c j)).β)),
    let ξ := ξ₀
    let T := jetPointFamily (jetManyLongAt c (i.comp PowerSeries.constantCoeff) a₁ a₃ b₂ x y b)
      (fun j => φ ((A (c j)).eval 0)/2) (fun j k => Bp *ᵥ ξ j k)
    let S := jetPointFamily (jetManyLongAt c e a₁ a₃ b₂ x y b)
      (fun j => φ ((A (c j)).eval u)/2) ξ
    ∀ (q : MvPolynomial Entry77Vars F) (J₀ : ℕ) (W L P A₀ C₁ : ℝ),
    0 ≤ W → p ≤ (2:ℝ)^W → 0 < L → ‖φ u‖ / ρ ≤ (2:ℝ)^(-L) →
    0 ≤ A₀ → 0 ≤ C₁ → (∀ m ∈ q.support, ‖φ (q.coeff m)‖ ≤ (2:ℝ)^A₀) →
    ∀ (b₀ : ℕ), MvPolynomial.C (b₀ : F) * q ∈ jetIntegral _ (integralClosure ℤ F).toSubring →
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
    ∀ X Y : Entry77Vars → MvPowerSeries σ K,
    entry77FixedPoint X = entry77FixedPoint Y →
    entry77MovingPoint X = S → entry77MovingPoint Y = T →
    (∀ i (d : σ →₀ ℕ), d.degree ≤ J₀ →
      ‖coeff d (entry77FixedPoint X i)‖ ≤ (2:ℝ)^(C₁*((d.degree:ℝ)+1))) →
    ∀ d : σ →₀ ℕ, d.degree ≤ J₀ →
    ‖coeff d (MvPolynomial.eval₂Hom (MvPowerSeries.C.comp φ) X q) -
      coeff d (MvPolynomial.eval₂Hom (MvPowerSeries.C.comp φ) Y poly)‖ ≤ (2:ℝ)^(-40*P)

theorem Entry77FullTailPath.priced {σ F K : Type} [Field F] [NumberField F] [NormedField K]
    [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [Algebra F K] [Fintype σ]
    {E₀ E₁ : WeierstrassCurve F} {Bp : Matrix (Fin 2) (Fin 2) K}
    {ξ₀ : Fin 2 → σ → Fin 2 → K} {p : ℝ}
    (tail : Entry77FullTailPath E₀ E₁ Bp ξ₀ p) :
    Entry77FullTailPathPriced E₀ E₁ Bp ξ₀ p := by
  classical
  unfold Entry77FullTailPathPriced
  intro φ i c
  have temp := tail.moving
  unfold Entry77FullTailPathMoving at temp
  obtain ⟨u,hu,ρ,hr,hr',path,h,E,d₀,r₀,k,C₀,hd,hr₀,hC,e,ex,es,run⟩ := temp
  refine ⟨u,hu,ρ,hr,hr',path,?_⟩
  intro W₀ A B
  refine ⟨h,?_⟩
  intro r
  refine ⟨E,d₀,r₀,k,C₀,hd,hr₀,hC,e,ex,es,?_⟩
  intro Ω G ff cc aa gg a₁ a₃ b₂ x y b mark ξ T S q J₀ W L P A₀ C₁ hW hw hL hl ha hc hq b₀ hb D R H den cost Q poly
  have ready := run Ω G a₁ a₃ b₂ x y b mark q J₀ W L P R hW hw hL hl
  have denpos : 0 < den := by unfold den; positivity
  have logbound : q ≠ 0 → Real.log den ≤ cost := by
    intro hq'
    obtain ⟨m,hm⟩ := MvPolynomial.support_nonempty.mpr hq'
    exact (ready m hm).2.1
  have mass := entry77RecombineClear (b₀:=b₀) (den:=den) (cost:=cost) q Q
    (fun m hm => (ready m hm).2.2.2.2.1)
  refine ⟨denpos,logbound,mass,entry77Recombine_degree q Q (fun m hm => (ready m hm).2.2.1),
    entry77Recombine_integral q Q hb (fun m hm => (ready m hm).2.2.2.1),
    fun m hm => (ready m hm).2.2.2.2.1,?_⟩
  intro X Y hf hs ht hx d hd'
  refine entry77RecombineBound q Q φ X Y hf J₀ P A₀ C₁ ha hc hq hx ?_ d hd'
  intro m hm j hj
  rw [hs,ht]
  exact (ready m hm).2.2.2.2.2 j hj
#print axioms Entry77FullTailPath.priced
end Q484.Katz
