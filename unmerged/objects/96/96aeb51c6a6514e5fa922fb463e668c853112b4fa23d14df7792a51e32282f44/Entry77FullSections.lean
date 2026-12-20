import Q484.CrystalFull.JetModelRealMark
import Q484.CrystalFull.JetModelTriple
import Q484.CrystalFull.JetManyLong
namespace Q484.Katz
open Q484.CrystalFull
open IsLocalRing Q484.Crystal Q484.Height WeierstrassCurve MvPowerSeries Matrix
variable {σ I : Type*} {K F : Type} [Field F] [CharZero F] [NormedField K] [CharZero K]
    [Fintype σ] [Fintype I] [IsUltrametricDist K] [CompleteSpace K]
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 5000000 in
open scoped Classical in
theorem entry77FullSections [IsAlgClosed K] (φ : F →+* K) (R : Subring K) [IsLocalRing R]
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
    ∀ T : Fin 2 → W.toAffine.Point, (∀ j, n • T j = 0) → (∀ j, T j ≠ 0) →
    ∃ x y d : Fin 2 → PowerSeries R,
    (∀ j, let z := jetLongNumerator a₁ a₃ b₂ (x j) (y j) (d j)
          let a := jetStandardBase (σ:=σ) φ A B h
          Nonempty (JetMarkedSection K Ω (killedBy (n*m) W.toAffine.Point)
            (jetLongSeries R.subtype (z 0)) (jetLongSeries R.subtype (z 1))
            (jetLongSeries R.subtype (z 2)) a.c a.B a.α a.β)) ∧
    (jetManyLongAt (fun _ => ()) (R.subtype.comp PowerSeries.constantCoeff)
      (fun _ => a₁) (fun _ => a₃) (fun _ => b₂) x y d =
      fun t => jetSectionTriple E₀ (jetLabelPoint v₀ (T t.1)) (B₀ (T t.1)) (RingHom.id K) t.2) ∧
    (jetManyLongAt (fun _ => ()) ev (fun _ => a₁) (fun _ => a₃) (fun _ => b₂) x y d =
      fun t => jetSectionTriple E₁ (jetLabelPoint v₁ (T t.1)) (B₁ (T t.1)) (RingHom.id K) t.2) := by
  intro J₀ A B Ω ι E E₀ E₁ J' W π a₁ a₃ b₂ h
  letI := jetModelFrac_charZero K
  obtain ⟨m,v₀,v₁,B₀,B₁,h₀,h₁,run⟩ := jetModelRealMark (σ:=σ) φ R ℓ mem hp c d₀ C D
    eqC eqD count u hu ev ex es n hn prime h
  refine ⟨m,v₀,v₁,B₀,B₁,h₀,h₁,?_⟩
  intro T ht nt
  choose x y d mark using fun j => run (T j) (ht j) (nt j)
  obtain ⟨ca,cb,cc⟩ := jetModelSeriesEval_five_center φ R.subtype c d₀ C D eqC eqD
  obtain ⟨ta,tb,tc⟩ := jetModelSeriesEval_five φ R.subtype c d₀ C D eqC eqD u ev ex es
  refine ⟨x,y,d,fun j => (mark j).1,?_,?_⟩
  · exact jetModelTriple (R.subtype.comp PowerSeries.constantCoeff) E₀ a₁ a₃ b₂ x y d ca cb cc
      (fun j => jetLabelPoint v₀ (T j)) (B₀ ∘ T)
      (fun j => ⟨(mark j).2.1,(mark j).2.2.1,(mark j).2.2.2.1⟩)
  · exact jetModelTriple ev E₁ a₁ a₃ b₂ x y d ta tb tc
      (fun j => jetLabelPoint v₁ (T j)) (B₁ ∘ T) (fun j => (mark j).2.2.2.2)
#print axioms entry77FullSections
end Q484.Katz
