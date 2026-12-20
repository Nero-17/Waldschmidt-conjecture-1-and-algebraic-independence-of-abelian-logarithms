import Q484.Katz.Entry77AtFrames
import Q484.CrystalFull.JetManyFramesForty
import Q484.CrystalFull.JetModelFivePath
import Q484.CrystalFull.JetModelBall
namespace Q484.Katz
open Q484.Crystal Q484.CrystalFull Q484.Smooth MvPowerSeries Matrix
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

def Entry77IntegralPath {F K : Type} [Field F] [NumberField F] [NormedField K]
    [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [Algebra F K]
    (E₀ E₁ : WeierstrassCurve F) (u : F) : Prop :=
    ∃ c d₀ : Fin 5 → traceTransportBall K,
      algebraMap F K ∘ jetModelCoeffs E₀ = (traceTransportBall K).subtype ∘ c ∧
      algebraMap F K ∘ jetModelSlope E₀ E₁ u = (traceTransportBall K).subtype ∘ d₀ ∧
      ((jetModelFive c d₀).map (Polynomial.evalRingHom 0)).IsElliptic

def Entry77FullTailPath {σ F K : Type} [Field F] [NumberField F] [NormedField K]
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
    (a₁ a₃ b₂ : Unit → PowerSeries (traceTransportBall K)) (x y b : (Fin 2) → PowerSeries (traceTransportBall K)) (J : ℕ)
    (d : σ →₀ ℕ) (_hj : d.degree < J) (f : MvPolynomial ((Fin 2) × Fin 3) F)
    (mark : ∀ j, let z := jetLongNumerator (a₁ (c j)) (a₃ (c j)) (b₂ (c j)) (x j) (y j) (b j); Nonempty (JetMarkedSection K (Ω j) (G j) (jetLongSeries i (z 0))
      (jetLongSeries i (z 1)) (jetLongSeries i (z 2)) (r (c j)).c (r (c j)).B (r (c j)).α (r (c j)).β)),
    let ξ := ξ₀
    let T := jetPointFamily (jetManyLongAt c (i.comp PowerSeries.constantCoeff) a₁ a₃ b₂ x y b)
      (fun j => φ ((A (c j)).eval 0)/2) (fun j k => Bp *ᵥ ξ j k)
    let S := jetPointFamily (jetManyLongAt c e a₁ a₃ b₂ x y b)
      (fun j => φ ((A (c j)).eval u)/2) ξ
    ∀ D b₀ : ℕ, f.totalDegree ≤ D → 0 < b₀ →
    MvPolynomial.C (b₀ : F) * f ∈ jetIntegral _ (integralClosure ℤ F).toSubring →
    ∀ W L P M : ℝ, 0 ≤ W → p ≤ (2:ℝ)^W → 0 < L → ‖φ u‖ / ρ ≤ (2:ℝ)^(-L) →
    0 ≤ M → jetGaussNorm φ f ≤ M →
    let H := ⌈(W*(E*(D+J+1) : ℕ) + (40*P + Real.logb 2 (max 1 M)))/L⌉₊
    let Q := jetManyTransport c A B f u H
    let den := r₀^(D+H*k)*(H.factorial*d₀^H*b₀)
    let cost := (H:ℝ)*Real.log ((H:ℝ)+2)+C₀*((D:ℝ)+H)
    0 < den ∧ Real.log den ≤ Real.log b₀ + cost ∧
    Q.totalDegree ≤ D+H*k ∧
    MvPolynomial.C (den : F) * Q ∈ jetIntegral _ (integralClosure ℤ F).toSubring ∧
    (∀ ψ : F →+* ℂ, Real.log (max 1 (simplexMass (MvPolynomial.map ψ (MvPolynomial.C (den : F) * Q)))) ≤
      Real.log b₀ + Real.log (max 1 (simplexMass (MvPolynomial.map ψ f))) + 2*cost) ∧
    ‖coeff d (MvPolynomial.aeval S (MvPolynomial.map φ f)) -
      coeff d (MvPolynomial.aeval T (MvPolynomial.map φ (jetManyTransport c A B f u H)))‖ ≤
      (2:ℝ)^(-40*P)
theorem Entry77Frames.fullTailPath {σ F K : Type} [Field F] [NumberField F] [NormedField K]
    [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [Algebra F K] [Fintype σ]
    {E₀ E₁ : WeierstrassCurve F} {Bp : Matrix (Fin 2) (Fin 2) K}
    (ξ₀ : Fin 2 → σ → Fin 2 → K)
    (frames : Entry77Frames (σ:=σ) ‖ξ₀‖ E₀ (fun _ : Unit => E₁) (fun _ => Bp))
    (good : ‖algebraMap F K E₀.Δ‖ = 1) {p : ℝ} (hp : 1 < p) :
    Entry77FullTailPath E₀ E₁ Bp ξ₀ p := by
  unfold Entry77FullTailPath
  intro φ i c
  unfold Entry77Frames at frames
  dsimp only at frames
  refine frames.elim fun u h₁ => ?_
  refine h₁.2.elim fun ρ h₂ => ?_
  refine h₂.2.2.elim fun a h₃ => ?_
  refine h₃.elim fun dir h₄ => ?_
  have hu := h₁.1
  have hr := h₂.1
  have hr' := h₂.2.1
  have ha := h₄.1
  have all := h₄.2
  obtain ⟨hd,_,_,h,U,fr,e,ex,es,hB⟩ := all ()
  refine ⟨u,hu,ρ,hr,hr',?_⟩
  have goodPath : ((jetModelFive a (dir ())).map (Polynomial.evalRingHom 0)).IsElliptic := by

    have eq₀ : ((jetModelFive a (dir ())).map (Polynomial.evalRingHom 0)).map i = E₀.map φ := by
      rw [jetModelFive_center]
      ext1
      · exact (congrFun ha 0).symm
      · exact (congrFun ha 1).symm
      · exact (congrFun ha 2).symm
      · exact (congrFun ha 3).symm
      · exact (congrFun ha 4).symm
    refine ⟨(jetModelBall_isUnit_iff _).mpr ?_⟩
    change ‖i ((jetModelFive a (dir ())).map (Polynomial.evalRingHom 0)).Δ‖ = 1
    rw [← WeierstrassCurve.map_Δ,eq₀,WeierstrassCurve.map_Δ]
    exact good
  refine ⟨⟨a,dir (),ha,hd,goodPath⟩,?_⟩
  intro W₀ A B
  let J₀ := jetModelFive a (dir ())
  have eq : W₀.map (Polynomial.mapRingHom φ) = J₀.map (Polynomial.mapRingHom i) := by
    unfold W₀ J₀
    rw [jetModelFive_map,jetModelFive_map,ha,hd]
  letI : (J₀.map (Polynomial.evalRingHom 0)).IsElliptic := goodPath
  obtain ⟨_,unit,disc,c4,_⟩ := jetModelInvariant_long φ i J₀ W₀
    (congrArg WeierstrassCurve.a₁ eq) (congrArg WeierstrassCurve.a₂ eq)
    (congrArg WeierstrassCurve.a₃ eq) (congrArg WeierstrassCurve.a₄ eq)
    (congrArg WeierstrassCurve.a₆ eq)
  refine ⟨h,?_⟩
  intro r
  have hf : ∀ t : Unit, JetManyFrames (σ:=σ) φ (A t) (B t) h i ρ
      (max (max ‖ξ₀‖ ‖ξ₀‖) ‖ξ₀‖) U := by
    intro t
    rw [max_self,max_self]
    exact fr
  obtain ⟨E,run⟩ := jetManyFrames_forty φ c A B (fun _ => h) i (fun x => x.property)
    ((norm_nonneg _).trans_lt hr) hr' hp (fun _ => J₀.Δ) (fun _ => J₀.c₄)
    (fun _ => unit) (fun _ => disc) (fun _ => c4) ξ₀ ξ₀ ξ₀ (fun _ => U) hf
  obtain ⟨d₀,r₀,k,C₀,h₀,h₁,h₂,e',_,es',bound⟩ := run u hr
  have he : e' = e := by
    apply RingHom.ext; intro s
    exact (es' s).unique (es s)
  rw [he] at bound
  refine ⟨E,d₀,r₀,k,C₀,h₀,h₁,h₂,e,ex,es,?_⟩
  intro Ω G ff cc aa gg a₁ a₃ b₂ x y b J d hj f mark ξ T S
  have result := bound (fun _ => false) 0 (fun _ => 0) Ω G a₁ a₃ b₂ x y b J d hj f mark
  dsimp only at result
  change U u e = Bp at hB
  rw [hB] at result
  exact result
#print axioms Entry77Frames.fullTailPath
end Q484.Katz
