import Q484.Katz.Entry77FullTailPathPriced
import Q484.Katz.Entry77FullSectionsBall
namespace Q484.Katz
open Q484.JointCrystal Q484.Height IsLocalRing WeierstrassCurve
open scoped Classical
open Q484.Crystal Q484.CrystalFull Q484.Smooth MvPowerSeries Matrix
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

theorem entry77FullTailSections {σ F K : Type} [Field F] [NumberField F] [NormedField K]
    [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [Algebra F K] [Fintype σ]
    (E₀ E₁ : WeierstrassCurve F) (Bp : Matrix (Fin 2) (Fin 2) K)
    (ξ₀ : Fin 2 → σ → Fin 2 → K) (p : ℝ)
    [IsAlgClosed K] (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization)
    (ℓ : ℕ) [Fact ℓ.Prime] (hπ : ‖(ℓ:K)‖ = (ℓ:ℝ)⁻¹)
    (good : ‖algebraMap F K E₀.Δ‖ = 1)
    (tail : Entry77FullTailPathPriced E₀ E₁ Bp ξ₀ p) :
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
    ∀ T' : Fin 2 → Z.toAffine.Point, (∀ j, n • T' j = 0) → (∀ j, T' j ≠ 0) →
    let T := jetPointFamily (fun t : Fin 2 × Fin 3 => jetSectionTriple U (jetLabelPoint v₀ (T' t.1)) (B₀ (T' t.1)) (RingHom.id K) t.2)
      (fun j => φ ((A (c j)).eval 0)/2) (fun j k => Bp *ᵥ ξ₀ j k)
    let S := jetPointFamily (fun t : Fin 2 × Fin 3 => jetSectionTriple V (jetLabelPoint v₁ (T' t.1)) (B₁ (T' t.1)) (RingHom.id K) t.2)
      (fun j => φ ((A (c j)).eval u)/2) ξ₀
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
      coeff d (MvPolynomial.eval₂Hom (MvPowerSeries.C.comp φ) Y poly)‖ ≤ (2:ℝ)^(-40*P) := by
  intro φ i c
  unfold Entry77FullTailPathPriced at tail
  run_tac
    let ctx ← Lean.getLCtx
    let tgt ← Lean.Elab.Tactic.getMainTarget
    let mut found := #[]
    let mut out := ""
    for _ in [:12] do
      let bad := fun (e : Lean.Expr) => e.isFVar && (ctx.find? e.fvarId!).isNone && !(found.contains e.fvarId!)
      let some v := tgt.find? bad | break
      found := found.push v.fvarId!
      let mut expr := tgt
      let mut path := ""
      for _ in [:500] do
        expr := expr.consumeMData
        if expr.isApp && (expr.appArg!.find? (· == v)).isSome then expr := expr.appArg!
        else if expr.isApp && (expr.appFn!.find? (· == v)).isSome then expr := expr.appFn!
        else if let .letE n t val b _ := expr then
          path := path ++ " " ++ n.toString
          expr := if (t.find? (· == v)).isSome then t else if (val.find? (· == v)).isSome then val else b
        else if expr.isLambda || expr.isForall then
          path := path ++ " " ++ expr.bindingName!.toString
          if (expr.bindingDomain!.find? (· == v)).isSome then expr := expr.bindingDomain!
          else expr := expr.bindingBody!
        else break
      out := out ++ " | " ++ (path.takeEnd 75).toString
    Lean.logError m!"{out}"
  revert tail
  rintro ⟨u,hu,ρ,hr,hr',path,h,E,d₀,r₀,k,C₀,hd,hr₀,hC,e,ex,es,run⟩
  refine ⟨u,hu,ρ,hr,hr',path,?_⟩
  intro W₀ A B
  refine ⟨h,?_⟩
  obtain ⟨cs,dir,eqC,eqD,_⟩ := path
  refine ⟨E,d₀,r₀,k,C₀,hd,hr₀,hC,e,ex,es,cs,dir,eqC,eqD,?_⟩
  intro J U V J' Z n hn prime
  obtain ⟨m,v₀,v₁,B₀,B₁,law₀,law₁,get⟩ :=
    entry77FullSectionsBall (σ:=σ) φ lattice uniform ℓ hπ E₀ E₁ good u cs dir eqC eqD
      (hr.trans hr') e ex es n hn prime h
  refine ⟨v₀,v₁,B₀,B₁,law₀,law₁,?_⟩
  intro T' ht nt
  obtain ⟨x,y,d,mark,center,recv⟩ := get T' ht nt
  letI := jetModelFrac_charZero K
  let a := Polynomial.aeval (PowerSeries.X : PowerSeries (traceTransportBall K))
  have out := run (fun _ => FractionRing (PowerSeries K)) (fun _ => killedBy (n*m) Z.toAffine.Point)
    (fun _ => a J.a₁) (fun _ => a J.a₃) (fun _ => a J.b₂) x y d mark
  dsimp only at out
  rw [center,recv] at out
  exact out
#print axioms entry77FullTailSections
end Q484.Katz
