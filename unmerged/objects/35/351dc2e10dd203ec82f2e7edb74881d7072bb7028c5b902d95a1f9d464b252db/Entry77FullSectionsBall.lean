import Q484.Katz.Entry77FullSections
import Q484.CrystalFull.JetModelComplete
import Q484.CrystalFull.JetModelSeriesChar
import Q484.CrystalFull.JetModelPullCount
import Q484.CrystalFull.JetModelBall
import Q484.JointCrystal.Entry75ReferencePresentation
namespace Q484.Katz
open Q484.CrystalFull Q484.JointCrystal
open IsLocalRing Q484.Crystal Q484.Height WeierstrassCurve MvPowerSeries Matrix
variable {σ : Type} {K F : Type} [Field F] [NumberField F] [NormedField K] [CharZero K]
    [Fintype σ] [IsUltrametricDist K] [CompleteSpace K]
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

theorem entry77FullSectionsCount [IsAlgClosed K] (φ : F →+* K)
    (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization)
    (E : WeierstrassCurve F) [E.IsElliptic] (d : ℕ) (hd : d ≠ 0) :
    Nat.card {T : (E.map φ).toAffine.Point // d • T = 0} = d^2 := by
  letI : Algebra F ℂ := (IsAlgClosed.lift : F →ₐ[ℚ] ℂ).toRingHom.toAlgebra
  let W := (E.toAffine.baseChange ℂ).baseChange ℂ
  letI : W.IsElliptic := by
    change ((E.map (algebraMap F ℂ)).map (algebraMap ℂ ℂ)).IsElliptic
    infer_instance
  obtain ⟨pp,h₂,h₃⟩ := lattice _ _ (entry75LongDiscriminant W)
  obtain ⟨π,surj,ker,_⟩ := entry75ShortCover uniform _ _ pp h₂ h₃
  obtain ⟨Λ,inj,periods,_⟩ := entry75OrientedPeriods pp
  let e := entry75ShortEquiv W
  refine jetModelPullCount (L:=ℂ) φ E (e.symm.toAddMonoidHom.comp π) Λ
    (e.symm.surjective.comp surj) inj ?_ d hd
  intro v
  change e.symm (π v) = 0 ↔ v ∈ Set.range Λ
  rw [← map_zero e.symm,e.symm.injective.eq_iff,ker,periods]
  rfl

local notation "R" => traceTransportBall K
theorem entry77FullSectionsBall [IsAlgClosed K] (φ : F →+* K)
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
  letI : Y₀.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (fun z => by
    rw [z,map_zero,norm_zero] at good
    exact zero_ne_one good)⟩
  letI := jetModelComplete_henselian K
  letI := jetModelSeriesChar (ℓ:=ℓ) (K:=K) (by simpa only [one_div] using hπ)
  letI := jetModelInterpolate_elliptic φ Y₀ c d₀ eqC good
  refine entry77FullSections (σ:=σ) φ R ℓ (fun _ => Iff.rfl) (Fact.out : ℓ.Prime) c d₀
    (jetModelCoeffs Y₀) (jetModelSlope Y₀ Y₁ u) eqC eqD ?_ u hu ev ex es n hn prime
  intro d hd
  rw [jetModelCenterCurve]
  exact entry77FullSectionsCount φ lattice uniform Y₀ d (fun h => hd (h.symm ▸ dvd_zero ℓ))
#print axioms entry77FullSectionsBall
end Q484.Katz
