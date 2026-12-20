import Q484.CrystalFull.JetModelLabeled
import Q484.CrystalFull.JetModelLabelGeneric
import Q484.CrystalFull.JetModelEvaluation
import Q484.CrystalFull.JetModelHensel

namespace Q484.CrystalFull
open IsLocalRing Q484.Crystal Q484.Height WeierstrassCurve MvPowerSeries Matrix

variable {σ I : Type*} {K F : Type} [Field F] [CharZero F] [NormedField K] [CharZero K]
    [Fintype σ] [Fintype I] [IsUltrametricDist K] [CompleteSpace K]

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2000000 in
open scoped Classical in
def JetModelGeometry (φ : F →+* K) (R : Subring K) [IsLocalRing R]
    [DecidableEq (ResidueField (PowerSeries R))] [DecidableEq K]
    (c d₀ : Fin 5 → R) (C D : Fin 5 → F)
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
    ∀ (n m : ℕ) (hn : 0 < n) (hm : Odd m) (large : 1 < m) (cop : Nat.Coprime m n)
    (card : Nat.card {P : W.toAffine.Point // m • P = 0} = m^2)
    (unit : IsUnit ((n*m:ℕ) : PowerSeries R))
    (size : Nat.card {P : W.toAffine.Point // (n*m) • P = 0} = (n*m)^2)
    (r₀ : E.toAffine.Point → W.toAffine.Point) (_hr₀ : TracePointResidue (ι.toRingHom.comp (PowerSeries.map R.subtype)) (residue (PowerSeries R)) E W r₀)
    (r₁ : E₀.toAffine.Point → W.toAffine.Point) (_hr₁ : TracePointResidue R.subtype π E₀ W r₁)
    (r : E₁.toAffine.Point → W.toAffine.Point) (_hr : TracePointResidue R.subtype π E₁ W r)
    {level : ℕ} (_unit : IsUnit (level : PowerSeries R))
    (_cardE : Nat.card {P : E.toAffine.Point // level • P = 0} = level^2)
    (_cardD : Nat.card {P : W.toAffine.Point // level • P = 0} = level^2)
    (_add₀ : JetLabelAdd level r₀) (_add₁ : JetLabelAdd level r₁) (_add : JetLabelAdd level r)
    (_small : (3 ∣ level ∧ IsUnit (3:PowerSeries R) ∧
      Nat.card {P : W.toAffine.Point // (3:ℕ) • P = 0} = 3^2) ∨
      (4 ∣ level ∧ IsUnit (4:PowerSeries R) ∧ Nat.card {P : W.toAffine.Point // (4:ℕ) • P = 0} = 4^2 ∧
        Nat.card {P : W.toAffine.Point // (2:ℕ) • P = 0} = 2^2))
    (_dvd : n*m ∣ level),
    ∃ (e : killedBy (n*m) E.toAffine.Point ≃+ killedBy (n*m) W.toAffine.Point)
    (v₀ : killedBy (n*m) E₀.toAffine.Point ≃+ killedBy (n*m) W.toAffine.Point)
    (v₁ : killedBy (n*m) E₁.toAffine.Point ≃+ killedBy (n*m) W.toAffine.Point),
    (∀ P, (e P).val = r₀ P.val) ∧ (∀ P, (v₀ P).val = r₁ P.val) ∧ (∀ P, (v₁ P).val = r P.val) ∧
    ∀ (b : W.toAffine.Point → Ω)
    (src : JetModelSlopeLaw W E e b)
    (B₀ B₁ : W.toAffine.Point → K)
    (center : JetModelSlopeLaw W E₀ v₀ B₀) (dst : JetModelSlopeLaw W E₁ v₁ B₁)
    (T : I → W.toAffine.Point) (ht : ∀ j, n • T j = 0) (nt : ∀ j, T j ≠ 0)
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

set_option maxHeartbeats 2000000 in
open scoped Classical in
theorem jetModelGeometric (φ : F →+* K) (R : Subring K) [IsLocalRing R]
    [DecidableEq (ResidueField (PowerSeries R))] [DecidableEq K]
    [HenselianRing R (maximalIdeal R)] (mem : ∀ a : K, a ∈ R ↔ ‖a‖ ≤ 1)
    (c d₀ : Fin 5 → R) (C D : Fin 5 → F) (eqC : φ ∘ C = R.subtype ∘ c) (eqD : φ ∘ D = R.subtype ∘ d₀)
    [((jetModelFive c d₀).map (Polynomial.evalRingHom 0)).IsElliptic]
    (ρ p N : ℝ) (hr : ρ < 1) (a v : Fin 5 → K)
    (P Z : Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 5) K)) :
    let J₀ := jetModelFive c d₀
    let A := (jetModelFive C D).c₄ * Polynomial.C (12:F)⁻¹
    let B := (jetModelFive C D).c₆ * Polynomial.C (216:F)⁻¹
    let a₁ := Polynomial.aeval (PowerSeries.X : PowerSeries R) J₀.a₁
    let a₃ := Polynomial.aeval (PowerSeries.X : PowerSeries R) J₀.a₃
    let b₂ := Polynomial.aeval (PowerSeries.X : PowerSeries R) J₀.b₂
    ∀ h : (A^3-27*B^2).eval 0 ≠ 0,
    JetModelTail.{_,_,_,_,0,0} (σ:=σ) (ι:=I) φ A B h R.subtype ρ p N a v a₁ a₃ b₂ P Z →
    JetModelGeometry (σ:=σ) (I:=I) φ R c d₀ C D ρ p N a v P Z := by
  intro J₀ A B a₁ a₃ b₂ h tail
  unfold JetModelGeometry
  intro _ _ _ Ω ι E
  let i := R.subtype
  have inj : Function.Injective i := fun _ _ h => Subtype.ext h
  letI := jetModelHensel R
  obtain ⟨L,t⟩ := jetModelLabeled (σ:=σ) (I:=I) φ i inj c d₀ C D eqC eqD ρ p N a v P Z h tail
  refine ⟨L,?_⟩
  intro u hu
  obtain ⟨ev,ex,es,tt⟩ := t u hu
  refine ⟨ev,ex,es,?_⟩
  intro E₀ E₁ J' W π n m hn hm large cop card unit size r₀ hr₀ r₁ hr₁ r hr₂ level un ce cw add₀ add₁ add small dvd
  letI : J'.IsElliptic := jetModelLabel_good c d₀
  letI : W.IsElliptic := by unfold W; infer_instance
  obtain ⟨χ,hχ,comm,localUnit,comm₀⟩ := jetModelEvaluation R mem (φ u) (hu.trans hr) ev ex es
  obtain ⟨e,v₀,v₁,he,hv₀,hv₁,coords⟩ := jetModelLabelGeneric φ i inj c d₀ C D eqC eqD (φ u) ev ex es
    PowerSeries.constantCoeff χ i π rfl (RingHom.ext hχ) comm₀ comm localUnit
    r₀ hr₀ r₁ hr₁ r hr₂ un ce cw add₀ add₁ add small dvd
  refine ⟨e,v₀,v₁,he,hv₀,hv₁,?_⟩
  intro b src B₀ B₁ center dst
  exact tt W n m hn hm large cop card e r₀ he b src unit size v₀ v₁ B₀ B₁ center dst coords

end Q484.CrystalFull

