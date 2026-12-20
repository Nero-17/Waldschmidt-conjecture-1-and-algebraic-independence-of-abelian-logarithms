import Q484.CrystalFull.JetModelTorsionLayer
import Q484.CrystalFull.JetComplexLabel
namespace Q484.CrystalFull
open IsLocalRing Q484.Crystal Q484.Height WeierstrassCurve MvPowerSeries Matrix
variable {σ I : Type*} {K F : Type} [Field F] [CharZero F] [NormedField K] [CharZero K]
    [Fintype σ] [Fintype I] [IsUltrametricDist K] [CompleteSpace K]

open scoped PeriodPair

def JetComplexLabelData {M Y : Type} [Field M] [DecidableEq M] [AddCommGroup Y]
    {n : ℕ} (E : WeierstrassCurve M) (e : killedBy n E.toAffine.Point ≃+ killedBy n Y) : Prop :=
  ∃ (j : M →+* ℂ) (L : PeriodPair) (z : killedBy n Y → ℂ),
    (∀ T, n • z T ∈ L.lattice) ∧
    (∀ T U, z T - z U ∈ L.lattice ↔ T = U) ∧
    (∀ T U, z T + z U - z (T+U) ∈ L.lattice) ∧
    (∀ T, z T ∈ L.lattice ↔ T = 0) ∧
    ∀ T, T ≠ 0 →
      ℘[L] (z T) = j (affineCoords E.toAffine (e.symm T).val false + E.b₂/12) ∧
      ℘'[L] (z T) = j (2*affineCoords E.toAffine (e.symm T).val true +
        E.a₁*affineCoords E.toAffine (e.symm T).val false + E.a₃)

open scoped Classical in
theorem jetComplexLabelData {M Y : Type} [Field M] [DecidableEq M] [AddCommGroup Y]
    {n : ℕ} (E : WeierstrassCurve M) (e : killedBy n E.toAffine.Point ≃+ killedBy n Y)
    (h : JetModelLayerPeriods E) : JetComplexLabelData E e := by
  obtain ⟨j,L,π,ker,coord,surj⟩ := h
  exact ⟨j,L,jetComplexLabel E e j L π ker coord surj⟩

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 550000 in
open scoped Classical in
def JetComplexLabelLayer (φ : F →+* K) (R : Subring K) [IsLocalRing R]
    (ℓ : ℕ) (c d₀ : Fin 5 → R) (C D : Fin 5 → F)
    (ρ p N : ℝ) (a v : Fin 5 → K)
    (P Z : Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 5) K))
    : Prop :=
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
    (_card : ∀ d : ℕ, ¬ ℓ ∣ d → Nat.card {P : W.toAffine.Point // d • P = 0} = d^2)
    (_finite : ∀ d : ℕ, ¬ ℓ ∣ d →
      JetModelSourceCharts (ι.toRingHom.comp (PowerSeries.map R.subtype)) E W d)
    (_src : JetModelLayerPeriods E) (_center : JetModelLayerPeriods E₀)
    (_dst : JetModelLayerPeriods E₁),
    ∃ (e : killedBy n E.toAffine.Point ≃+ killedBy n W.toAffine.Point)
    (v₀ : killedBy n E₀.toAffine.Point ≃+ killedBy n W.toAffine.Point)
    (v₁ : killedBy n E₁.toAffine.Point ≃+ killedBy n W.toAffine.Point),
    (∀ P, (e P).val = r₀ P.val) ∧ (∀ P, (v₀ P).val = r₁ P.val) ∧ (∀ P, (v₁ P).val = r P.val) ∧
    JetComplexLabelData E e ∧ JetComplexLabelData E₀ v₀ ∧ JetComplexLabelData E₁ v₁ ∧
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
theorem jetComplexLabelLayer (φ : F →+* K) (R : Subring K) [IsLocalRing R]
    (ℓ : ℕ) (c d₀ : Fin 5 → R) (C D : Fin 5 → F)
    (ρ p N : ℝ) (a v : Fin 5 → K)
    (P Z : Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 5) K))
    (layer : JetModelTorsionLayer (σ:=σ) (I:=I) φ R ℓ c d₀ C D ρ p N a v P Z) :
    JetComplexLabelLayer (σ:=σ) (I:=I) φ R ℓ c d₀ C D ρ p N a v P Z := by
  unfold JetComplexLabelLayer
  unfold JetModelTorsionLayer at layer
  intro J₀ A B Ω ι E
  obtain ⟨L,t⟩ := layer
  refine ⟨L,?_⟩
  intro u hu
  obtain ⟨ev,ex,es,tt⟩ := t u hu
  refine ⟨ev,ex,es,?_⟩
  intro E₀ E₁ J' W π n hn prime r₀ hr₀ r₁ hr₁ r hr card finite src center dst
  obtain ⟨e,v₀,v₁,he,h₀,h₁,law⟩ := tt n hn prime r₀ hr₀ r₁ hr₁ r hr card finite src center dst
  exact ⟨e,v₀,v₁,he,h₀,h₁,jetComplexLabelData E e src,jetComplexLabelData E₀ v₀ center,
    jetComplexLabelData E₁ v₁ dst,law⟩

end Q484.CrystalFull

