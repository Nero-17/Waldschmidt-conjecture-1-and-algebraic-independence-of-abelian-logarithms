import Q484.CrystalFull.JetModelTriple

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height WeierstrassCurve MvPowerSeries Matrix

variable {σ F R I : Type*} {K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] [CommRing R]
    [Fintype σ] [Fintype I] [IsUltrametricDist K] [CompleteSpace K]

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2000000 in
open scoped Classical in
theorem jetModelEndpoints (φ : F →+* K) (i : R →+* K)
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
    ∀ (k : Type) [Field k] [DecidableEq k] (W : WeierstrassCurve k)
    (n m : ℕ) (hn : 0 < n) (hm : Odd m) (large : 1 < m) (cop : Nat.Coprime m n)
    (card : Nat.card {P : W.toAffine.Point // m • P = 0} = m^2)
    (e : killedBy (n*m) E.toAffine.Point ≃+ killedBy (n*m) W.toAffine.Point)
    (r : E.toAffine.Point → W.toAffine.Point) (he : ∀ P, (e P).val = r P.val)
    (b : W.toAffine.Point → Ω)
    (src : ∀ T U, (n*m) • T = 0 → (n*m) • U = 0 → T ≠ 0 → U ≠ 0 →
      affineCoords W.toAffine T false ≠ affineCoords W.toAffine U false →
      TraceSlopeRep E.toAffine (affineCoords E.toAffine (jetLabelPoint e T) false)
        (affineCoords E.toAffine (jetLabelPoint e T) true)
        (affineCoords E.toAffine (jetLabelPoint e U) false)
        (affineCoords E.toAffine (jetLabelPoint e U) true)
        (b T-E.a₁/2) (b U-E.a₁/2) (b (T+U)-E.a₁/2))
    (T : I → W.toAffine.Point) (ht : ∀ j, n • T j = 0) (nt : ∀ j, T j ≠ 0)
    (x y d : I → PowerSeries R)
    (hx : ∀ j, ι (PowerSeries.map i (x j)) = affineCoords E.toAffine (jetLabelPoint e (T j)) false)
    (hy : ∀ j, ι (PowerSeries.map i (y j)) = affineCoords E.toAffine (jetLabelPoint e (T j)) true)
    (hd : ∀ j, ι (PowerSeries.map i (d j)) = b (T j)-E.a₁/2)
    (P₀ : I → E₀.toAffine.Point) (P₁ : I → E₁.toAffine.Point) (b₀ b₁ : I → K)
    (coords₀ : ∀ j, i (PowerSeries.constantCoeff (x j)) = affineCoords E₀.toAffine (P₀ j) false ∧
      i (PowerSeries.constantCoeff (y j)) = affineCoords E₀.toAffine (P₀ j) true ∧
      i (PowerSeries.constantCoeff (d j)) = b₀ j-E₀.a₁/2)
    (coords₁ : ∀ j, ev (x j) = affineCoords E₁.toAffine (P₁ j) false ∧
      ev (y j) = affineCoords E₁.toAffine (P₁ j) true ∧ ev (d j) = b₁ j-E₁.a₁/2)
    (J H : ℕ) (w : σ →₀ ℕ) (_hj : w.degree < J) (f : MvPolynomial (I × Fin 3) F)
    (ξ : I → σ → Fin 2 → K) (hξ : ∀ j t k, ‖ξ j t k‖ ≤ N),
    let comparison := Q484.Crystal.traceGauge (-(E₀.b₂/12)) *
      P.map (Q484.Crystal.traceTransportValue a) *
      (Z.map (Q484.Crystal.traceTransportValue (a+φ u•v)) * Q484.Crystal.traceGauge (E₁.b₂/12))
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
  obtain ⟨L,t⟩ := jetModelGenericMarked (σ:=σ) (I:=I) φ i c d₀ C D eqC eqD ρ p N a v P Z h tail
  refine ⟨L,?_⟩
  intro u hu
  obtain ⟨ev,ex,es,tt⟩ := t u hu
  refine ⟨ev,ex,es,?_⟩
  intro E₀ E₁ k _ _ W n m hn hm large cop card e r he b src T ht nt x y d hx hy hd
    P₀ P₁ b₀ b₁ coords₀ coords₁ J H w hj f ξ hξ
  have bound := tt k W n m hn hm large cop card e r he b src T ht nt x y d hx hy hd J H w hj f ξ hξ
  obtain ⟨ca,cb,cc⟩ := jetModelSeriesEval_five_center φ i c d₀ C D eqC eqD
  obtain ⟨ta,tb,tc⟩ := jetModelSeriesEval_five φ i c d₀ C D eqC eqD u ev ex es
  have cen := jetModelTriple (i.comp PowerSeries.constantCoeff) E₀ a₁ a₃ b₂ x y d ca cb cc P₀ b₀ coords₀
  have dst := jetModelTriple ev E₁ a₁ a₃ b₂ x y d ta tb tc P₁ b₁ coords₁
  change i (PowerSeries.constantCoeff b₂) = E₀.b₂ at cc
  change ev b₂ = E₁.b₂ at tc
  dsimp only [a₁,a₃,b₂,J₀] at cen dst cc tc
  simp only [cen,dst,cc,tc] at bound
  exact bound

end Q484.CrystalFull
