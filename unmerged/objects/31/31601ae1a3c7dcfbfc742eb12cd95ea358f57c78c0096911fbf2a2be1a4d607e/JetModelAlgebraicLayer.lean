import Q484.CrystalFull.JetModelBoundAdd
import Q484.CrystalFull.JetModelSlopeAlgebraic
import Q484.Crystal.TraceCount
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
def JetModelAlgebraicLayer (φ : F →+* K) (R : Subring K) [IsLocalRing R]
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
    (r : E₁.toAffine.Point → W.toAffine.Point) (_hr : TracePointResidue R.subtype π E₁ W r),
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
theorem jetModelAlgebraicLayer [IsAlgClosed K] (φ : F →+* K) (R : Subring K) [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)] (ℓ : ℕ) [CharP (ResidueField (PowerSeries R)) ℓ]
    (mem : ∀ a : K, a ∈ R ↔ ‖a‖ ≤ 1)
    (hp : ℓ.Prime) (c d₀ : Fin 5 → R) (C D : Fin 5 → F)
    (eqC : φ ∘ C = R.subtype ∘ c) (eqD : φ ∘ D = R.subtype ∘ d₀)
    [((jetModelFive c d₀).map (Polynomial.evalRingHom 0)).IsElliptic]
    (ρ p N : ℝ) (a v : Fin 5 → K)
    (P Z : Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 5) K))
    (radius : ρ < 1)
    (count : TraceTorsionCount.{0} ℓ)
    (test : ∀ (k : Type) [Field k] [DecidableEq k], ∀ (W : WeierstrassCurve k)
      [W.IsElliptic] (n : ℕ), (n:k) ≠ 0 → JetModelDivisionTest W n)
    (geo : JetModelGeometry (σ:=σ) (I:=I) φ R c d₀ C D ρ p N a v P Z) :
    JetModelAlgebraicLayer (σ:=σ) (I:=I) φ R ℓ c d₀ C D ρ p N a v P Z := by
  unfold JetModelAlgebraicLayer
  intro J₀ A B Ω ι E
  letI := jetModelHensel R
  letI := jetModelFrac_charZero K
  letI : E.IsElliptic := jetModelGeneric_good φ R.subtype c d₀ C D eqC eqD ι
  obtain ⟨L,t⟩ := geo
  refine ⟨L,?_⟩
  intro u hu
  obtain ⟨ev,ex,es,tt⟩ := t u hu
  refine ⟨ev,ex,es,?_⟩
  intro E₀ E₁ J' W π n hn prime r₀ hr₀ r₁ hr₁ r hr 
  letI : J'.IsElliptic := jetModelLabel_good c d₀
  letI := jetModelSpecialClosed R mem
  letI : W.IsElliptic := by unfold W; infer_instance
  have card (d : ℕ) (good : ¬ ℓ ∣ d) :
      Nat.card {T : W.toAffine.Point // d • T = 0} = d^2 :=
    count (ResidueField (PowerSeries R)) W d
      (Nat.pos_of_ne_zero (fun h => good (h.symm ▸ dvd_zero ℓ))) good
  obtain ⟨m,_,_,_,odd,large,cop,level,_,dvd,good,unit,un,small⟩ :=
    jetModelSmall R hp hn prime
  have counts (d : ℕ) (hd : d ∣ level) := card d (fun h => good (dvd_trans h hd))
  have small' := jetModelSmall_card small counts
  have source : E = J'.map (ι.toRingHom.comp (PowerSeries.map R.subtype)) :=
    (jetModelGeneric_map φ R.subtype c d₀ C D eqC eqD ι).symm
  have posL : 0 < level := Nat.pos_of_ne_zero (fun h => good (h.symm ▸ dvd_zero ℓ))
  have chart : JetModelSourceCharts (ι.toRingHom.comp (PowerSeries.map R.subtype)) E W level := by
    rw [source]
    exact jetModelHenselCharts J' _ level unit counts
      (test _ W level (by simpa only [map_natCast] using (unit.map (residue (PowerSeries R))).ne_zero))
      (test _ _ level (by simpa only [map_natCast] using
        (unit.map (ι.toRingHom.comp (PowerSeries.map R.subtype))).ne_zero))
  have bd (M : Type) [Field M] [DecidableEq M] [CharZero M] (V : WeierstrassCurve M) [V.IsElliptic] :=
    jetModelDivisionBound V level (by exact_mod_cast posL.ne') (test M V)
  have lift := jetModelSourceLift _ E W level r₀ hr₀ chart
  obtain ⟨ce,add₀⟩ := jetModelBoundAdd J' _ (residue (PowerSeries R)) E W source rfl
    r₀ hr₀ posL (card level good) (bd _ E) lift
  obtain ⟨χ,hχ,comm,localUnit,comm₀⟩ := jetModelEvaluation R mem (φ u) (hu.trans radius) ev ex es
  letI : IsLocalHom π := ⟨fun a ha => localUnit a ha.ne_zero⟩
  have cu : E₀ = J'.map (R.subtype.comp PowerSeries.constantCoeff) :=
    jetModelLabel_fiber φ R.subtype c d₀ C D eqC eqD 0 _ (jetModelSeriesEval_center R.subtype)
  have cv : E₁ = J'.map (R.subtype.comp χ) := by
    rw [show R.subtype.comp χ = ev from RingHom.ext hχ]
    exact jetModelLabel_fiber φ R.subtype c d₀ C D eqC eqD (φ u) _ (jetModelSeriesEval R.subtype (φ u) ev ex es)
  letI : E₀.IsElliptic := by rw [cu]; infer_instance
  letI : E₁.IsElliptic := by rw [cv]; infer_instance
  have inj := jetModelLabel_inj R.subtype (fun _ _ h => Subtype.ext h)
  have add₁ := jetModelBoundSpecial W J' _ inj PowerSeries.constantCoeff R.subtype π comm₀
    E E₀ source cu rfl r₀ hr₀ r₁ hr₁ posL (card level good) (bd _ E₀) add₀ lift
  have add := jetModelBoundSpecial W J' _ inj χ R.subtype π comm
    E E₁ source cv rfl r₀ hr₀ r hr posL (card level good) (bd _ E₁) add₀ lift
  have size := counts (n*m) dvd
  obtain ⟨e,v₀,v₁,he,hv₀,hv₁,law⟩ := tt n m hn odd large cop
    (counts m (dvd_trans (dvd_mul_left m n) dvd)) un size r₀ hr₀ r₁ hr₁ r hr unit ce
    (card level good) add₀ add₁ add small' dvd
  have pos := Nat.mul_pos hn (lt_trans Nat.zero_lt_one large)
  obtain ⟨b,hb⟩ := jetModelSlope_algebraic W E e pos size
  obtain ⟨b₀,h₀⟩ := jetModelSlope_algebraic W E₀ v₀ pos size
  obtain ⟨b₁,h₁⟩ := jetModelSlope_algebraic W E₁ v₁ pos size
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




