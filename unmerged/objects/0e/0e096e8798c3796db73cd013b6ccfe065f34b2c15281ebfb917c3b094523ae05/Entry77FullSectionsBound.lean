import Q484.Katz.Entry77FullSectionsBall
import Q484.Katz.Entry77FixedMarkLong
namespace Q484.Katz
open Q484.CrystalFull Q484.JointCrystal
open IsLocalRing Q484.Crystal Q484.Height WeierstrassCurve MvPowerSeries Matrix
variable {σ : Type} {K F : Type} [Field F] [NumberField F] [NormedField K] [CharZero K]
    [Fintype σ] [IsUltrametricDist K] [CompleteSpace K]
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

local notation "R" => traceTransportBall K
theorem entry77FullSectionsBound [IsAlgClosed K] (φ : F →+* K)
    (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization)
    (ℓ : ℕ) [Fact ℓ.Prime] (hπ : ‖(ℓ:K)‖ = (ℓ:ℝ)⁻¹)
    (Y₀ Y₁ : WeierstrassCurve F) (good : ‖φ Y₀.Δ‖ = 1)
    (u : F) (c d₀ : Fin 5 → R)
    (eqC : φ ∘ jetModelCoeffs Y₀ = (traceTransportBall K).subtype ∘ c)
    (eqD : φ ∘ jetModelSlope Y₀ Y₁ u = (traceTransportBall K).subtype ∘ d₀)
    (hu : ‖φ u‖ < 1) (ev : PowerSeries R →+* K) (ex : ev PowerSeries.X = φ u)
    (es : ∀ s : PowerSeries R, HasSum (fun n : ℕ => (traceTransportBall K).subtype (PowerSeries.coeff n s) * (φ u)^n) (ev s))
    (n : ℕ) (hn : 0 < n) (prime : ¬ ℓ ∣ n) :
    let C := jetModelCoeffs Y₀
    let D := jetModelSlope Y₀ Y₁ u
    let J₀ := jetModelFive c d₀
    let A := (jetModelFive C D).c₄ * Polynomial.C (12:F)⁻¹
    let B := (jetModelFive C D).c₆ * Polynomial.C (216:F)⁻¹
    let Ω := FractionRing (PowerSeries K)
    let ι := jetModelFracι K
    let E := (jetModelFive C D).map
      ((Polynomial.aeval (ι PowerSeries.X) : Polynomial K →ₐ[K] Ω).toRingHom.comp (Polynomial.mapRingHom φ))
    let E₀ := (jetModelFive C D).map ((Polynomial.evalRingHom 0).comp (Polynomial.mapRingHom φ))
    let E₁ := (jetModelFive C D).map ((Polynomial.evalRingHom (φ u)).comp (Polynomial.mapRingHom φ))
    let J' := J₀.map (Polynomial.aeval (PowerSeries.X : PowerSeries R) : Polynomial R →ₐ[R] PowerSeries R).toRingHom
    let W := J'.map (residue (PowerSeries R))
    let π := (residue (PowerSeries R)).comp (PowerSeries.C : R →+* PowerSeries R)
    let a₁ := Polynomial.aeval (PowerSeries.X : PowerSeries R) J₀.a₁
    let a₃ := Polynomial.aeval (PowerSeries.X : PowerSeries R) J₀.a₃
    let b₂ := Polynomial.aeval (PowerSeries.X : PowerSeries R) J₀.b₂
    ∀ h : (A^3-27*B^2).eval 0 ≠ 0,
    ∃ (m : ℕ) (v₀ : killedBy n E₀.toAffine.Point ≃+ killedBy n W.toAffine.Point)
      (v₁ : killedBy n E₁.toAffine.Point ≃+ killedBy n W.toAffine.Point)
      (B₀ B₁ : W.toAffine.Point → K),
    JetModelSlopeLaw W E₀ v₀ B₀ ∧ JetModelSlopeLaw W E₁ v₁ B₁ ∧
    (∀ t : W.toAffine.Point, n • t = 0 → t ≠ 0 → ∀ j : Fin 3,
      ‖jetSectionTriple E₀ (jetLabelPoint v₀ t) (B₀ t) (RingHom.id K) j‖ ≤ 1 / ‖(12:K)‖) ∧
    ∀ T : Fin 2 → W.toAffine.Point, (∀ j, n • T j = 0) → (∀ j, T j ≠ 0) →
    ∃ x y d : Fin 2 → PowerSeries R,
    (∀ j, let z := jetLongNumerator a₁ a₃ b₂ (x j) (y j) (d j)
          let a := jetStandardBase (σ:=σ) φ A B h
          Nonempty (JetMarkedSection K Ω (killedBy (n*m) W.toAffine.Point)
            (jetLongSeries (traceTransportBall K).subtype (z 0)) (jetLongSeries (traceTransportBall K).subtype (z 1))
            (jetLongSeries (traceTransportBall K).subtype (z 2)) a.c a.B a.α a.β)) ∧
    (jetManyLongAt (fun _ => ()) ((traceTransportBall K).subtype.comp PowerSeries.constantCoeff)
      (fun _ => a₁) (fun _ => a₃) (fun _ => b₂) x y d =
      fun t => jetSectionTriple E₀ (jetLabelPoint v₀ (T t.1)) (B₀ (T t.1)) (RingHom.id K) t.2) ∧
    (jetManyLongAt (fun _ => ()) ev (fun _ => a₁) (fun _ => a₃) (fun _ => b₂) x y d =
      fun t => jetSectionTriple E₁ (jetLabelPoint v₁ (T t.1)) (B₁ (T t.1)) (RingHom.id K) t.2) := by
  intro C D J₀ A B Ω ι E E₀ E₁ J' W π a₁ a₃ b₂ h
  obtain ⟨m,v₀,v₁,B₀,B₁,law₀,law₁,run⟩ := entry77FullSectionsBall (σ:=σ) φ lattice uniform ℓ hπ
    Y₀ Y₁ good u c d₀ eqC eqD hu ev ex es n hn prime h
  refine ⟨m,v₀,v₁,B₀,B₁,law₀,law₁,?_,run⟩
  intro t ht nt j
  obtain ⟨x,y,d,_,center,_⟩ := run (fun _ => t) (fun _ => ht) (fun _ => nt)
  have bound := entry77FixedMarkLong ((traceTransportBall K).subtype.comp PowerSeries.constantCoeff)
    (fun s => (PowerSeries.constantCoeff s).property) a₁ a₃ b₂ x y d (0,j)
  rw [center] at bound
  exact bound
#print axioms entry77FullSectionsBound
end Q484.Katz
