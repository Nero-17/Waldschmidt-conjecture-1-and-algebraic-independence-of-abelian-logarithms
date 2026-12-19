import Q484.CrystalFull.JetModelMarked
import Q484.CrystalFull.JetModelFrac
import Q484.CrystalFull.JetModelGenericGood

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height WeierstrassCurve MvPowerSeries Matrix

variable {σ F R I : Type*} {K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] [CommRing R]
    [Fintype σ] [Fintype I] [IsUltrametricDist K] [CompleteSpace K]

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2000000 in
open scoped Classical in
theorem jetModelGenericMarked (φ : F →+* K) (i : R →+* K)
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
    (J H : ℕ) (w : σ →₀ ℕ) (_hj : w.degree < J) (f : MvPolynomial (I × Fin 3) F)
    (ξ : I → σ → Fin 2 → K) (hξ : ∀ j t k, ‖ξ j t k‖ ≤ N),
    let comparison := Q484.Crystal.traceGauge (-(i (PowerSeries.constantCoeff b₂)/12)) *
      P.map (Q484.Crystal.traceTransportValue a) *
      (Z.map (Q484.Crystal.traceTransportValue (a+φ u•v)) * Q484.Crystal.traceGauge (ev b₂/12))
    let T := jetPointFamily (jetLongAt (i.comp PowerSeries.constantCoeff) a₁ a₃ b₂ x y d)
      (fun _ => φ (A.eval 0)/2) (fun j k => comparison *ᵥ ξ j k)
    let S := jetPointFamily (jetLongAt ev a₁ a₃ b₂ x y d)
      (fun _ => φ (A.eval u)/2) ξ
    ‖coeff w (MvPolynomial.aeval S (MvPolynomial.map φ f)) -
      coeff w (MvPolynomial.aeval T (MvPolynomial.map φ (jetStandardTransport A B f u H)))‖ ≤
      jetGaussNorm φ f * p^(L*(f.totalDegree+J+1)) * (‖φ u‖ / ρ)^(H+1) := by
  intro J₀ A B a₁ a₃ b₂ h tail Ω ι E
  letI := jetModelFrac_charZero K
  letI : E.IsElliptic := jetModelGeneric_good φ i c d₀ C D eqC eqD ι
  obtain ⟨hA,hB,ha₁,ha₃,hb₂⟩ := jetModelGeneric φ i c d₀ C D eqC eqD ι
  obtain ⟨L,t⟩ := jetModelMarked (σ:=σ) (I:=I) φ A B h i ρ p N a v a₁ a₃ b₂ P Z tail
  refine ⟨L,?_⟩
  intro u hu
  obtain ⟨ev,ex,es,tt⟩ := t u hu
  refine ⟨ev,ex,es,?_⟩
  intro k _ _ W n m hn hm large cop card e r he b src T ht nt x y d hx hy hd
  exact tt Ω k (jetPowerFraction K) ι (jetModelFrac_inj K) (jetModelFrac_diff K)
    W E hA hB n m hn hm large cop card e r he b src T ht nt x y d ha₁ ha₃ hb₂ hx hy hd

end Q484.CrystalFull
