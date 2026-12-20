import Q484.CrystalFull.JetModelRealMark
import Q484.Crystal.TraceResidueMap
namespace Q484.JointCrystal
open Q484.CrystalFull
open IsLocalRing Q484.Crystal Q484.Height WeierstrassCurve MvPowerSeries Matrix
variable {σ I : Type*} {K F : Type} [Field F] [CharZero F] [NormedField K] [CharZero K]
    [Fintype σ] [Fintype I] [IsUltrametricDist K] [CompleteSpace K]
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 5000000 in
open scoped Classical in
theorem manyPairMovingMark [IsAlgClosed K] (φ : F →+* K) (R : Subring K) [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)] (ℓ : ℕ) [CharP (ResidueField (PowerSeries R)) ℓ]
    (mem : ∀ a : K, a ∈ R ↔ ‖a‖ ≤ 1)
    (hp : ℓ.Prime) (c d₀ : Fin 5 → R) (C D : Fin 5 → F)
    (eqC : φ ∘ C = R.subtype ∘ c) (eqD : φ ∘ D = R.subtype ∘ d₀)
    [((jetModelFive c d₀).map (Polynomial.evalRingHom 0)).IsElliptic]
    (count : ∀ d : ℕ, ¬ ℓ ∣ d → Nat.card {T :
      ((jetModelFive C D).map ((Polynomial.evalRingHom 0).comp (Polynomial.mapRingHom φ))).toAffine.Point //
        d • T = 0} = d^2)
    (u : F) (hu : ‖φ u‖ < 1) (ev : PowerSeries R →+* K) (ex : ev PowerSeries.X = φ u)
    (es : ∀ s : PowerSeries R, HasSum (fun n : ℕ => R.subtype (PowerSeries.coeff n s) * (φ u)^n) (ev s))
    (n : ℕ) (hn : 0 < n) (prime : ¬ ℓ ∣ n) :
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
    ∀ T : W.toAffine.Point, n • T = 0 → T ≠ 0 →
    ∃ x y d : PowerSeries R,
    (let z := jetLongNumerator a₁ a₃ b₂ x y d
     let a := jetStandardBase (σ:=σ) φ A B h
     Nonempty (JetMarkedSection K Ω (killedBy (n*m) W.toAffine.Point)
       (jetLongSeries R.subtype (z 0)) (jetLongSeries R.subtype (z 1))
       (jetLongSeries R.subtype (z 2)) a.c a.B a.α a.β)) ∧

    affineCoords E₀.toAffine (jetLabelPoint v₀ T) false + E₀.b₂/12 =
      R.subtype (PowerSeries.constantCoeff x) + R.subtype (PowerSeries.constantCoeff b₂)/12 ∧
    2*affineCoords E₀.toAffine (jetLabelPoint v₀ T) true +
        E₀.a₁*affineCoords E₀.toAffine (jetLabelPoint v₀ T) false + E₀.a₃ =
      2*R.subtype (PowerSeries.constantCoeff y) + R.subtype (PowerSeries.constantCoeff a₁) *
        R.subtype (PowerSeries.constantCoeff x) + R.subtype (PowerSeries.constantCoeff a₃) ∧
    B₀ T = R.subtype (PowerSeries.constantCoeff d) + R.subtype (PowerSeries.constantCoeff a₁)/2 ∧
    affineCoords E₁.toAffine (jetLabelPoint v₁ T) false + E₁.b₂/12 = ev x + ev b₂/12 ∧
    2*affineCoords E₁.toAffine (jetLabelPoint v₁ T) true +
        E₁.a₁*affineCoords E₁.toAffine (jetLabelPoint v₁ T) false + E₁.a₃ =
      2*ev y + ev a₁*ev x + ev a₃ ∧
    B₁ T = ev d + ev a₁/2 := by
  intro J₀ A B Ω ι E E₀ E₁ J' W π a₁ a₃ b₂ h
  obtain ⟨m,v₀,v₁,B₀,B₁,sl₀,sl₁,sections⟩ :=
    jetModelRealMark (σ:=σ) φ R ℓ mem hp c d₀ C D eqC eqD count u hu ev ex es n hn prime h
  refine ⟨m,v₀,v₁,B₀,B₁,sl₀,sl₁,?_⟩
  intro T ht nt
  obtain ⟨x,y,d,mark,hx,hy,hd,hx',hy',hd'⟩ := sections T ht nt
  obtain ⟨ha,hb,hc⟩ := jetModelSeriesEval_five_center φ R.subtype c d₀ C D eqC eqD
  obtain ⟨ha',hb',hc'⟩ := jetModelSeriesEval_five φ R.subtype c d₀ C D eqC eqD u ev ex es
  change R.subtype (PowerSeries.constantCoeff a₁) = E₀.a₁ at ha
  change R.subtype (PowerSeries.constantCoeff a₃) = E₀.a₃ at hb
  change R.subtype (PowerSeries.constantCoeff b₂) = E₀.b₂ at hc
  change ev a₁ = E₁.a₁ at ha'
  change ev a₃ = E₁.a₃ at hb'
  change ev b₂ = E₁.b₂ at hc'
  refine ⟨x,y,d,mark,?_,?_,?_,?_,?_,?_⟩
  · rw [hx,hc]
  · rw [hy,ha,hx,hb]
  · rw [hd,ha,sub_add_cancel]
  · rw [hx',hc']
  · rw [hy',ha',hx',hb']
  · rw [hd',ha',sub_add_cancel]
#print axioms manyPairMovingMark
end Q484.JointCrystal
