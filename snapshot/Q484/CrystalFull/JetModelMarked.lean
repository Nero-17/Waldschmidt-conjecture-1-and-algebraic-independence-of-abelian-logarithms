import Q484.CrystalFull.JetModelOpenDisk
import Q484.CrystalFull.JetSectionLong

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height WeierstrassCurve MvPowerSeries Matrix

variable {σ F R I : Type*} {K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] [CommRing R]
    [Fintype σ] [Fintype I] [IsUltrametricDist K] [CompleteSpace K]

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2000000 in
theorem jetModelMarked (φ : F →+* K) (A B : Polynomial F)
    (h : (A^3-27*B^2).eval 0 ≠ 0) (i : R →+* K) (ρ p N : ℝ)
    (a v : Fin 5 → K) (a₁ a₃ b₂ : PowerSeries R)
    (P Z : Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 5) K))
    (tail : JetModelTail.{_,_,_,_,0,0} (σ:=σ) (ι:=I) φ A B h i ρ p N a v a₁ a₃ b₂ P Z) :
    ∃ L : ℕ, ∀ (u : F) (hu : ‖φ u‖ < ρ),
    ∃ ev : PowerSeries R →+* K, ev PowerSeries.X = φ u ∧
    (∀ s : PowerSeries R, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ u)^n) (ev s)) ∧
    ∀ (Ω k : Type) [Field Ω] [CharZero Ω] [Algebra K Ω] [Field k]
    [DecidableEq Ω] [DecidableEq k]
    (D : Derivation K Ω Ω) (ι : PowerSeries K →ₐ[K] Ω) (inj : Function.Injective ι)
    (diff : ∀ g, D (ι g) = ι (PowerSeries.derivative g))
    (W : WeierstrassCurve k) (E : WeierstrassCurve Ω) [E.IsElliptic]
    (hA : Polynomial.aeval (ι PowerSeries.X) (A.map φ) = E.c₄/12)
    (hB : Polynomial.aeval (ι PowerSeries.X) (B.map φ) = E.c₆/216)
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
    (ha₁ : ι (PowerSeries.map i a₁) = E.a₁) (ha₃ : ι (PowerSeries.map i a₃) = E.a₃)
    (hb₂ : ι (PowerSeries.map i b₂) = E.b₂)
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
  obtain ⟨L,t⟩ := tail
  refine ⟨L,?_⟩
  intro u hu
  obtain ⟨ev,ex,es,tt⟩ := t u hu
  refine ⟨ev,ex,es,?_⟩
  intro Ω k _ _ _ _ _ _ D ι inj diff W E _ hA hB n m hn hm large cop card e r he b src
    T ht nt x y d ha₁ ha₃ hb₂ hx hy hd J H w hj f ξ hξ
  refine tt Ω (killedBy (n*m) W.toAffine.Point) x y d J H w hj f ξ ?_ hξ
  intro j
  exact jetSection_long_source (σ:=σ) φ A B h D ι inj diff W E hA hB n m hn hm large cop card
    e r he b src (T j) (ht j) (nt j) i a₁ a₃ b₂ (x j) (y j) (d j) ha₁ ha₃ hb₂ (hx j) (hy j) (hd j)

end Q484.CrystalFull
