import Q484.Katz.Entry77FixedMark
namespace Q484.Katz
open Q484.CrystalFull
open IsLocalRing Q484.Crystal Q484.Height WeierstrassCurve MvPowerSeries Matrix
variable {σ I : Type*} {K F : Type} [Field F] [CharZero F] [NormedField K] [CharZero K]
    [Fintype σ] [Fintype I] [IsUltrametricDist K] [CompleteSpace K]
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 5000000 in
open scoped Classical in
theorem entry77FixedMarkReal [IsAlgClosed K] (φ : F →+* K) (R : Subring K) [IsLocalRing R]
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
    ∃ (v₀ : killedBy n E₀.toAffine.Point ≃+ killedBy n W.toAffine.Point)
      (v₁ : killedBy n E₁.toAffine.Point ≃+ killedBy n W.toAffine.Point)
      (B₀ B₁ : W.toAffine.Point → K),
    JetModelSlopeLaw W E₀ v₀ B₀ ∧ JetModelSlopeLaw W E₁ v₁ B₁ ∧
    ∀ T : W.toAffine.Point, n • T = 0 → T ≠ 0 →
    (∀ j, ‖jetSectionTriple E₀ (jetLabelPoint v₀ T) (B₀ T) (RingHom.id K) j‖ ≤ 1 / ‖(12:K)‖) ∧
    (∀ j, ‖jetSectionTriple E₁ (jetLabelPoint v₁ T) (B₁ T) (RingHom.id K) j‖ ≤ 1 / ‖(12:K)‖) := by
  intro J₀ A B Ω ι E E₀ E₁ J' W π a₁ a₃ b₂ h
  obtain ⟨m,v₀,v₁,B₀,B₁,law₀,law₁,mark⟩ :=
    jetModelRealMark (σ:=Unit) φ R ℓ mem hp c d₀ C D eqC eqD count u hu ev ex es n hn prime h
  refine ⟨v₀,v₁,B₀,B₁,law₀,law₁,?_⟩
  intro T ht nt
  obtain ⟨x,y,d,_,cx,cy,cd,rx,ry,rd⟩ := mark T ht nt
  have bd : ∀ a : R, ‖R.subtype a‖ ≤ 1 := fun a => (mem _).mp a.property
  have cu : E₀ = J'.map (R.subtype.comp PowerSeries.constantCoeff) :=
    jetModelLabel_fiber φ R.subtype c d₀ C D eqC eqD 0 _ (jetModelSeriesEval_center R.subtype)
  have cv : E₁ = J'.map ev :=
    jetModelLabel_fiber φ R.subtype c d₀ C D eqC eqD (φ u) _ (jetModelSeriesEval R.subtype (φ u) ev ex es)
  exact ⟨entry77FixedMark (R.subtype.comp PowerSeries.constantCoeff) (fun s => bd _) J' E₀ cu
      (jetLabelPoint v₀ T) (B₀ T) x y d cx cy cd,
    entry77FixedMark ev (jetSection_eval_bound R.subtype bd (φ u) hu ev es) J' E₁ cv
      (jetLabelPoint v₁ T) (B₁ T) x y d rx ry rd⟩
#print axioms entry77FixedMarkReal
end Q484.Katz
