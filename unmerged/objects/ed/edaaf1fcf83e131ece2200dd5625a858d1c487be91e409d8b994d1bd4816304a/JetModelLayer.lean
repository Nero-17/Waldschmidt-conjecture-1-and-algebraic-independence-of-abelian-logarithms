import Q484.CrystalFull.JetModelGeometric
import Q484.CrystalFull.JetModelSmall
import Q484.CrystalFull.JetModelSourceCard
import Q484.CrystalFull.JetModelSlopePeriod

namespace Q484.CrystalFull
open IsLocalRing Q484.Crystal Q484.Height WeierstrassCurve MvPowerSeries Matrix
open scoped PeriodPair

section
variable {k L : Type} [Field k] [Field L] [DecidableEq k] [DecidableEq L]
    (W : WeierstrassCurve k) (E : WeierstrassCurve L) {n m : ℕ}
    (e : killedBy m E.toAffine.Point ≃+ killedBy m W.toAffine.Point)

theorem jetModelLayerPoint (dvd : n ∣ m) (T : W.toAffine.Point) (ht : n • T = 0) :
    jetLabelPoint (jetLabelDown e dvd) T = jetLabelPoint e T := by
  rw [jetLabelPoint_val _ _ ht,jetLabelPoint_val _ _ (jetLabelMultiple dvd ht)]
  rfl

theorem jetModelLayerSlope (dvd : n ∣ m) (b : W.toAffine.Point → L)
    (law : JetModelSlopeLaw W E e b) : JetModelSlopeLaw W E (jetLabelDown e dvd) b := by
  intro T U ht hu nt nu sep
  rw [jetModelLayerPoint W E e dvd T ht,jetModelLayerPoint W E e dvd U hu]
  exact law T U (jetLabelMultiple dvd ht) (jetLabelMultiple dvd hu) nt nu sep

open scoped Classical in
def JetModelLayerPeriods {M : Type} [Field M] [DecidableEq M] (V : WeierstrassCurve M) : Prop :=
  ∃ (j : M →+* ℂ) (p : PeriodPair) (π : ℂ →+ (V.map j).toAffine.Point),
    (∀ z, π z = 0 ↔ z ∈ p.lattice) ∧
    (∀ z ∉ p.lattice,
      ℘[p] z = affineCoords (V.map j).toAffine (π z) false + (V.map j).b₂/12 ∧
      ℘'[p] z = 2*affineCoords (V.map j).toAffine (π z) true +
        (V.map j).a₁*affineCoords (V.map j).toAffine (π z) false + (V.map j).a₃) ∧
    Function.Surjective π ∧
    ∃ r : V.toAffine.Point →+ (V.map j).toAffine.Point, Function.Injective r ∧
      ∀ P, P ≠ 0 → ∀ a, affineCoords (V.map j).toAffine (r P) a =
        j (affineCoords V.toAffine P a)

open scoped Classical in
theorem jetModelLayerPeriods [CharZero L] (pos : 0 < m)
    (card : Nat.card {P : W.toAffine.Point // m • P = 0} = m^2)
    (periods : JetModelLayerPeriods E) :
    ∃ b : W.toAffine.Point → L, JetModelSlopeLaw W E e b := by
  obtain ⟨j,p,π,ker,coord,surj,r,inj,xy⟩ := periods
  exact jetModelSlope_uniformization W E e pos card j p π ker coord surj r inj xy

end

variable {σ I : Type*} {K F : Type} [Field F] [CharZero F] [NormedField K] [CharZero K]
    [Fintype σ] [Fintype I] [IsUltrametricDist K] [CompleteSpace K]

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 550000 in
open scoped Classical in
def JetModelLayer (φ : F →+* K) (R : Subring K) [IsLocalRing R]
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
    (_card : ∀ d : ℕ, ¬ ℓ ∣ d → Nat.card {P : W.toAffine.Point // d • P = 0} = d^2)
    (_finite : ∀ d : ℕ, ¬ ℓ ∣ d →
      JetModelSourceCharts (ι.toRingHom.comp (PowerSeries.map R.subtype)) E W d ∧
      JetLabelAdd d r₀ ∧ JetLabelAdd d r₁ ∧ JetLabelAdd d r)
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
theorem jetModelLayer (φ : F →+* K) (R : Subring K) [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)] (ℓ : ℕ) [CharP (ResidueField (PowerSeries R)) ℓ]
    (hp : ℓ.Prime) (c d₀ : Fin 5 → R) (C D : Fin 5 → F)
    (eqC : φ ∘ C = R.subtype ∘ c) (eqD : φ ∘ D = R.subtype ∘ d₀)
    [((jetModelFive c d₀).map (Polynomial.evalRingHom 0)).IsElliptic]
    (ρ p N : ℝ) (a v : Fin 5 → K)
    (P Z : Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 5) K))
    (geo : JetModelGeometry (σ:=σ) (I:=I) φ R c d₀ C D ρ p N a v P Z) :
    JetModelLayer (σ:=σ) (I:=I) φ R ℓ c d₀ C D ρ p N a v P Z := by
  unfold JetModelLayer
  intro J₀ A B Ω ι E
  letI := jetModelHensel R
  letI := jetModelFrac_charZero K
  letI : E.IsElliptic := jetModelGeneric_good φ R.subtype c d₀ C D eqC eqD ι
  obtain ⟨L,t⟩ := geo
  refine ⟨L,?_⟩
  intro u hu
  obtain ⟨ev,ex,es,tt⟩ := t u hu
  refine ⟨ev,ex,es,?_⟩
  intro E₀ E₁ J' W π n hn prime r₀ hr₀ r₁ hr₁ r hr card finite src center dst
  obtain ⟨m,_,_,_,odd,large,cop,level,_,dvd,good,unit,un,small⟩ :=
    jetModelSmall R hp hn prime
  have counts (d : ℕ) (hd : d ∣ level) := card d (fun h => good (dvd_trans h hd))
  have small' := jetModelSmall_card small counts
  obtain ⟨chart,add₀,add₁,add⟩ := finite level good
  have source : E = J'.map (ι.toRingHom.comp (PowerSeries.map R.subtype)) :=
    (jetModelGeneric_map φ R.subtype c d₀ C D eqC eqD ι).symm
  have ce := jetModelSourceCardSmall _ E W level r₀ hr₀ J' source rfl unit add₀ small'
    (card level good) chart
  have size := counts (n*m) dvd
  obtain ⟨e,v₀,v₁,he,hv₀,hv₁,law⟩ := tt n m hn odd large cop
    (counts m (dvd_trans (dvd_mul_left m n) dvd)) un size r₀ hr₀ r₁ hr₁ r hr unit ce
    (card level good) add₀ add₁ add small' dvd
  have pos := Nat.mul_pos hn (lt_trans Nat.zero_lt_one large)
  obtain ⟨b,hb⟩ := jetModelLayerPeriods W E e pos size src
  obtain ⟨b₀,h₀⟩ := jetModelLayerPeriods W E₀ v₀ pos size center
  obtain ⟨b₁,h₁⟩ := jetModelLayerPeriods W E₁ v₁ pos size dst
  have d : n ∣ n*m := dvd_mul_right n m
  refine ⟨jetLabelDown e d,jetLabelDown v₀ d,jetLabelDown v₁ d,jetLabelDown_spec e d he,
    jetLabelDown_spec v₀ d hv₀,jetLabelDown_spec v₁ d hv₁,b,b₀,b₁,
    jetModelLayerSlope W E e d b hb,jetModelLayerSlope W E₀ v₀ d b₀ h₀,
    jetModelLayerSlope W E₁ v₁ d b₁ h₁,?_⟩
  intro T ht nt J H w hj f ξ hξ
  have c₀ : (fun j => jetLabelPoint (jetLabelDown v₀ d) (T j)) =
      (fun j => jetLabelPoint v₀ (T j)) := funext fun j => jetModelLayerPoint W E₀ v₀ d _ (ht j)
  have c₁ : (fun j => jetLabelPoint (jetLabelDown v₁ d) (T j)) =
      (fun j => jetLabelPoint v₁ (T j)) := funext fun j => jetModelLayerPoint W E₁ v₁ d _ (ht j)
  rw [c₀,c₁]
  exact law b hb b₀ b₁ h₀ h₁ T ht nt J H w hj f ξ hξ

end Q484.CrystalFull
