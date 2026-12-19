import Q484.CrystalFull.JetModelEndpoints
import Q484.CrystalFull.JetModelSlope
import Q484.CrystalFull.JetModelLabelFiber

namespace Q484.CrystalFull
open IsLocalRing Q484.Crystal Q484.Height WeierstrassCurve MvPowerSeries Matrix

variable {σ F I : Type*} {K R : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] [CommRing R] [IsLocalRing R] [DecidableEq (ResidueField (PowerSeries R))] [DecidableEq K]
    [Fintype σ] [Fintype I] [IsUltrametricDist K] [CompleteSpace K]

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2000000 in
open scoped Classical in
theorem jetModelLabeled (φ : F →+* K) (i : R →+* K) (inj : Function.Injective i)
    (c d₀ : Fin 5 → R) (C D : Fin 5 → F) (eqC : φ ∘ C = i ∘ c) (eqD : φ ∘ D = i ∘ d₀)
    [((jetModelFive c d₀).map (Polynomial.evalRingHom 0)).IsElliptic]
    (ρ p N : ℝ) (a v : Fin 5 → K)
    (P Z : Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 5) K)) :
    let J₀ := jetModelFive c d₀
    let A := (jetModelFive C D).c₄ * Polynomial.C (12:F)⁻¹
    let B := (jetModelFive C D).c₆ * Polynomial.C (216:F)⁻¹
    let a₁ := Polynomial.aeval (PowerSeries.X : PowerSeries R) J₀.a₁
    let a₃ := Polynomial.aeval (PowerSeries.X : PowerSeries R) J₀.a₃
    let b₂ := Polynomial.aeval (PowerSeries.X : PowerSeries R) J₀.b₂
    ∀ h : (A^3-27*B^2).eval 0 ≠ 0,
    JetModelTail.{_,_,_,_,0,0} (σ:=σ) (ι:=I) φ A B h i ρ p N a v a₁ a₃ b₂ P Z →
    let Ω := FractionRing (PowerSeries K)
    let ι := jetModelFracι K
    let E := (jetModelFive C D).map
      ((Polynomial.aeval (ι PowerSeries.X) : Polynomial K →ₐ[K] Ω).toRingHom.comp (Polynomial.mapRingHom φ))
    letI := jetModelGeneric_good φ i c d₀ C D eqC eqD ι
    ∃ L : ℕ, ∀ (u : F) (hu : ‖φ u‖ < ρ),
    ∃ ev : PowerSeries R →+* K, ev PowerSeries.X = φ u ∧
    (∀ s : PowerSeries R, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ u)^n) (ev s)) ∧
    let E₀ := (jetModelFive C D).map ((Polynomial.evalRingHom 0).comp (Polynomial.mapRingHom φ))
    let E₁ := (jetModelFive C D).map ((Polynomial.evalRingHom (φ u)).comp (Polynomial.mapRingHom φ))
    ∀ (W : WeierstrassCurve (ResidueField (PowerSeries R))) [W.IsElliptic]
    (n m : ℕ) (hn : 0 < n) (hm : Odd m) (large : 1 < m) (cop : Nat.Coprime m n)
    (card : Nat.card {P : W.toAffine.Point // m • P = 0} = m^2)
    (e : killedBy (n*m) E.toAffine.Point ≃+ killedBy (n*m) W.toAffine.Point)
    (r : E.toAffine.Point → W.toAffine.Point) (he : ∀ P, (e P).val = r P.val)
    (b : W.toAffine.Point → Ω)
    (src : JetModelSlopeLaw W E e b)
    (unit : IsUnit ((n*m:ℕ) : PowerSeries R))
    (size : Nat.card {P : W.toAffine.Point // (n*m) • P = 0} = (n*m)^2)
    (v₀ : killedBy (n*m) E₀.toAffine.Point ≃+ killedBy (n*m) W.toAffine.Point)
    (v₁ : killedBy (n*m) E₁.toAffine.Point ≃+ killedBy (n*m) W.toAffine.Point)
    (B₀ B₁ : W.toAffine.Point → K)
    (center : JetModelSlopeLaw W E₀ v₀ B₀) (dst : JetModelSlopeLaw W E₁ v₁ B₁)
    (coords : ∃ x y : W.toAffine.Point → PowerSeries R, ∀ T, (n*m) • T = 0 → T ≠ 0 →
      ι (PowerSeries.map i (x T)) = affineCoords E.toAffine (jetLabelPoint e T) false ∧
      ι (PowerSeries.map i (y T)) = affineCoords E.toAffine (jetLabelPoint e T) true ∧
      residue (PowerSeries R) (x T) = affineCoords W.toAffine T false ∧
      residue (PowerSeries R) (y T) = affineCoords W.toAffine T true ∧
      i (PowerSeries.constantCoeff (x T)) = affineCoords E₀.toAffine (jetLabelPoint v₀ T) false ∧
      i (PowerSeries.constantCoeff (y T)) = affineCoords E₀.toAffine (jetLabelPoint v₀ T) true ∧
      ev (x T) = affineCoords E₁.toAffine (jetLabelPoint v₁ T) false ∧
      ev (y T) = affineCoords E₁.toAffine (jetLabelPoint v₁ T) true)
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
      jetGaussNorm φ f * p^(L*(f.totalDegree+J+1)) * (‖φ u‖ / ρ)^(H+1) := by
  intro J₀ A B a₁ a₃ b₂ h tail Ω ι E
  letI := jetModelFrac_charZero K
  letI : E.IsElliptic := jetModelGeneric_good φ i c d₀ C D eqC eqD ι
  obtain ⟨L,t⟩ := jetModelEndpoints (σ:=σ) (I:=I) φ i c d₀ C D eqC eqD ρ p N a v P Z h tail
  refine ⟨L,?_⟩
  intro u hu
  obtain ⟨ev,ex,es,tt⟩ := t u hu
  refine ⟨ev,ex,es,?_⟩
  intro E₀ E₁ W _ n m hn hm large cop card e r he b src unit size v₀ v₁ B₀ B₁ center dst coords T ht nt
  obtain ⟨x,y,xy⟩ := coords
  obtain ⟨d,hd⟩ := jetModelSlope_both W (n*m) unit size
    (ι.toRingHom.comp (PowerSeries.map i)) (jetModelLabel_inj i inj) E e b src x y
    (i.comp PowerSeries.constantCoeff) ev E₀ E₁ v₀ v₁ B₀ B₁ center dst xy
  have hT (j : I) : (n*m) • T j = 0 := by
    rw [mul_nsmul,ht]
    exact nsmul_zero m
  refine tt _ W n m hn hm large cop card e r he b src T ht nt (x ∘ T) (y ∘ T) (d ∘ T)
    (fun j => (xy _ (hT j) (nt j)).1) (fun j => (xy _ (hT j) (nt j)).2.1)
    (fun j => (hd _ (hT j) (nt j)).1) (fun j => jetLabelPoint v₀ (T j))
    (fun j => jetLabelPoint v₁ (T j)) (B₀ ∘ T) (B₁ ∘ T) ?_ ?_
  · intro j
    obtain ⟨_,_,_,_,hx,hy,_⟩ := xy _ (hT j) (nt j)
    exact ⟨hx,hy,(hd _ (hT j) (nt j)).2.1⟩
  · intro j
    obtain ⟨_,_,_,_,_,_,hx,hy⟩ := xy _ (hT j) (nt j)
    exact ⟨hx,hy,(hd _ (hT j) (nt j)).2.2⟩

end Q484.CrystalFull
