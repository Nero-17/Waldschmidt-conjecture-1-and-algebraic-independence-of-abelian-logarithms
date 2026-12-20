import Q484.CrystalFull.JetModelTorsionLayer
import Q484.CrystalFull.JetModelEtaleTorsion
import Q484.CrystalFull.JetModelSpecialClosed
namespace Q484.CrystalFull
open IsLocalRing Q484.Crystal Q484.Height WeierstrassCurve MvPowerSeries Matrix
variable {σ I : Type*} {K F : Type} [Field F] [CharZero F] [NormedField K] [CharZero K]
    [Fintype σ] [Fintype I] [IsUltrametricDist K] [CompleteSpace K]

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 550000 in
open scoped Classical in
def JetModelEtaleLayer (φ : F →+* K) (R : Subring K) [IsLocalRing R]
    (ℓ : ℕ) (c d₀ : Fin 5 → R) (C D : Fin 5 → F)
    (ρ p N : ℝ) (a v : Fin 5 → K)
    (P Z : Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 5) K)) : Prop :=
    let J₀ := jetModelFive c d₀
    let A := (jetModelFive C D).c₄ * Polynomial.C (12:F)⁻¹
    let B := (jetModelFive C D).c₆ * Polynomial.C (216:F)⁻¹
    let Ω := FractionRing (PowerSeries K)
    let ι := jetModelFracι K
    let E := (jetModelFive C D).map
      ((Polynomial.aeval (ι PowerSeries.X) : Polynomial K →ₐ[K] Ω).toRingHom.comp (Polynomial.mapRingHom φ))
    ∃ L : ℕ, ∀ (u : F) (hu : ‖φ u‖ < ρ),
    ∃ ev : PowerSeries R →+* K, ev PowerSeries.X = φ u ∧
    (∀ s : PowerSeries R, HasSum (fun n : ℕ => R.subtype (PowerSeries.coeff n s) * (φ u)^n) (ev s)) ∧
    let E₀ := (jetModelFive C D).map ((Polynomial.evalRingHom 0).comp (Polynomial.mapRingHom φ))
    let E₁ := (jetModelFive C D).map ((Polynomial.evalRingHom (φ u)).comp (Polynomial.mapRingHom φ))
    let J' := J₀.map (Polynomial.aeval (PowerSeries.X : PowerSeries R) : Polynomial R →ₐ[R] PowerSeries R).toRingHom
    let W := J'.map (residue (PowerSeries R))
    let π := (residue (PowerSeries R)).comp (PowerSeries.C : R →+* PowerSeries R)
    ∀ (n : ℕ) (_hn : 0 < n) (_prime : ¬ ℓ ∣ n)
    (r₀ : E.toAffine.Point → W.toAffine.Point) (_hr₀ : TracePointResidue (ι.toRingHom.comp (PowerSeries.map R.subtype)) (residue (PowerSeries R)) E W r₀)
    (r₁ : E₀.toAffine.Point → W.toAffine.Point) (_hr₁ : TracePointResidue R.subtype π E₀ W r₁)
    (r : E₁.toAffine.Point → W.toAffine.Point) (_hr : TracePointResidue R.subtype π E₁ W r)
    (_src : JetModelLayerPeriods E) (_center : JetModelLayerPeriods E₀)
    (_dst : JetModelLayerPeriods E₁),
    ∃ (e : killedBy n E.toAffine.Point ≃+ killedBy n W.toAffine.Point)
    (v₀ : killedBy n E₀.toAffine.Point ≃+ killedBy n W.toAffine.Point)
    (v₁ : killedBy n E₁.toAffine.Point ≃+ killedBy n W.toAffine.Point),
    (∀ P, (e P).val = r₀ P.val) ∧ (∀ P, (v₀ P).val = r₁ P.val) ∧ (∀ P, (v₁ P).val = r P.val) ∧
    ∃ (b : W.toAffine.Point → Ω) (B₀ B₁ : W.toAffine.Point → K),
    JetModelSlopeLaw W E e b ∧ JetModelSlopeLaw W E₀ v₀ B₀ ∧ JetModelSlopeLaw W E₁ v₁ B₁ ∧
    ∀ (T : I → W.toAffine.Point) (ht : ∀ j, n • T j = 0) (nt : ∀ j, T j ≠ 0)
    (J H : ℕ) (w : σ →₀ ℕ) (_hj : w.degree < J) (f : MvPolynomial (I × Fin 3) F)
    (ξ : I → σ → Fin 2 → K) (hξ : ∀ j t k, ‖ξ j t k‖ ≤ N),
    let comparison := Q484.Crystal.traceGauge (-(E₀.b₂/12)) *
      P.map (Q484.Crystal.traceTransportValue a) *
      (Z.map (Q484.Crystal.traceTransportValue (a+φ u•v)) * Q484.Crystal.traceGauge (E₁.b₂/12))
    let P₀ := fun j => jetLabelPoint v₀ (T j)
    let P₁ := fun j => jetLabelPoint v₁ (T j)
    let b₀ := B₀ ∘ T
    let b₁ := B₁ ∘ T
    let T := jetPointFamily (fun t => jetSectionTriple E₀ (P₀ t.1) (b₀ t.1) (RingHom.id K) t.2)
      (fun _ => φ (A.eval 0)/2) (fun j k => comparison *ᵥ ξ j k)
    let S := jetPointFamily (fun t => jetSectionTriple E₁ (P₁ t.1) (b₁ t.1) (RingHom.id K) t.2)
      (fun _ => φ (A.eval u)/2) ξ
    ‖coeff w (MvPolynomial.aeval S (MvPolynomial.map φ f)) -
      coeff w (MvPolynomial.aeval T (MvPolynomial.map φ (jetStandardTransport A B f u H)))‖ ≤
      jetGaussNorm φ f * p^(L*(f.totalDegree+J+1)) * (‖φ u‖ / ρ)^(H+1)

set_option maxHeartbeats 2500000 in
open scoped Classical in
theorem jetModelEtaleLayer [IsAlgClosed K] (φ : F →+* K) (R : Subring K) [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)] (ℓ : ℕ) [CharP (ResidueField (PowerSeries R)) ℓ]
    (mem : ∀ a : K, a ∈ R ↔ ‖a‖ ≤ 1)
    (hp : ℓ.Prime) (c d₀ : Fin 5 → R) (C D : Fin 5 → F)
    (eqC : φ ∘ C = R.subtype ∘ c) (eqD : φ ∘ D = R.subtype ∘ d₀)
    [((jetModelFive c d₀).map (Polynomial.evalRingHom 0)).IsElliptic]
    (ρ p N : ℝ) (a v : Fin 5 → K)
    (P Z : Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 5) K))
    (radius : ρ < 1)
    (et : ∀ (W : WeierstrassCurve (PowerSeries R)) [W.IsElliptic] (n : ℕ),
      IsUnit (n : PowerSeries R) → JetModelEtaleTorsion W n)
    (geo : JetModelGeometry (σ:=σ) (I:=I) φ R c d₀ C D ρ p N a v P Z) :
    JetModelEtaleLayer (σ:=σ) (I:=I) φ R ℓ c d₀ C D ρ p N a v P Z := by
  obtain ⟨L,t⟩ := jetModelTorsionLayer φ R ℓ mem hp c d₀ C D eqC eqD ρ p N a v P Z radius geo
  unfold JetModelEtaleLayer
  intro J₀ A B Ω ι E
  refine ⟨L,?_⟩
  intro u hu
  obtain ⟨ev,ex,es,tt⟩ := t u hu
  refine ⟨ev,ex,es,?_⟩
  intro E₀ E₁ J' W π n hn prime r₀ hr₀ r₁ hr₁ r hr src center dst
  letI : J'.IsElliptic := jetModelLabel_good c d₀
  letI := jetModelSpecialClosed R mem
  letI : HenselianLocalRing (PowerSeries R) := by
    letI := jetModelHensel R
    constructor
    intro f hm a ha hd
    exact HenselianRing.is_henselian (I := maximalIdeal (PowerSeries R)) f hm a ha
      (hd.map (Ideal.Quotient.mk _))
  refine tt n hn prime r₀ hr₀ r₁ hr₁ r hr ?_ ?_ src center dst
  · intro d hd
    exact jetModelEtaleTorsion_count J' d (et J' d (residue_prime_to_isUnit hd))
  · intro d hd
    have source : E = J'.map (ι.toRingHom.comp (PowerSeries.map R.subtype)) :=
      (jetModelGeneric_map φ R.subtype c d₀ C D eqC eqD ι).symm
    change JetModelSourceCharts (ι.toRingHom.comp (PowerSeries.map R.subtype)) E W d
    rw [source]
    exact jetModelStrictCharts _ _ _ d
      (jetModelEtaleTorsion_sections J' d (et J' d (residue_prime_to_isUnit hd)) _)
end Q484.CrystalFull
