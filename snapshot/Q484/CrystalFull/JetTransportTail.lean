import Q484.CrystalFull.JetCenter
import Q484.CrystalFull.JetFrame
import Q484.CrystalFull.JetEmbeddedTail

namespace Q484.CrystalFull
open MvPowerSeries
variable {σ ι F K : Type*} [Field F] [CharZero F] [NormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K]

theorem jetTransport_rename (φ : F →+* K)
    (g : HorizontalCoordinates ι → MvPowerSeries σ K)
    (P : MvPolynomial (ι × Fin 3) F) :
    MvPolynomial.eval₂ C g (MvPolynomial.map φ
      (MvPolynomial.rename (Sum.inl : ι × Fin 3 → HorizontalCoordinates ι) P)) =
      MvPolynomial.aeval (g ∘ Sum.inl) (MvPolynomial.map φ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp; rfl
  | add p q hp hq => simp only [map_add,MvPolynomial.eval₂_add,hp,hq]
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.eval₂_mul,hp,MvPolynomial.rename_X,MvPolynomial.map_X,
      MvPolynomial.eval₂_X,MvPolynomial.aeval_X,Function.comp_apply]

theorem jetTransport_tail (φ : F →+* K) {ρ δ : ℝ} (hr : 0 < ρ)
    (hd : 0 < δ) (hd' : δ ≤ 1) (Δ : Polynomial F) (hΔ : Δ.eval 0 ≠ 0)
    (D : Derivation F (MvPolynomial (HorizontalCoordinates ι) F)
      (MvPolynomial (HorizontalCoordinates ι) F))
    (f : MvPolynomial (ι × Fin 3) F)
    (P : MvPolynomial (HorizontalCoordinates ι) F) (eqP : P = MvPolynomial.rename (Sum.inl : ι × Fin 3 → HorizontalCoordinates ι) f)
    (g : HorizontalCoordinates ι → MvPowerSeries (Option σ) K)
    (hX : g (.inr false) = X none)
    (hw : g (.inr true) = (Polynomial.aeval (X none : MvPowerSeries (Option σ) K) (Δ.map φ))⁻¹)
    (flow : ∀ i, pderiv none (g i) = jetEval φ g (D (MvPolynomial.X i)))
    {M A : ℝ} (ha : 1 ≤ A) (hp : ∀ i, ‖φ (P.coeff i)‖ ≤ M)
    (hg : ∀ i, (mixedJetRadius ρ δ hr hd).Bound (g i) A)
    (u : F) (hu : ‖φ u‖ < ρ) (J H : ℕ)
    (d : σ →₀ ℕ) (hj : (d.mapDomain some).degree ≤ J)
    (T S : ι × Fin 3 → MvPowerSeries σ K)
    (hT : ∀ i, jetCenter (g (.inl i)) = T i)
    (hS : ∀ i, jetEndpoint (φ u) (g (.inl i)) = S i) :
    ‖coeff d (MvPolynomial.aeval S (MvPolynomial.map φ f)) -
      coeff d (MvPolynomial.aeval T (MvPolynomial.map φ (centralTransport Δ D P u H)))‖ ≤
      M * A^P.totalDegree / δ^J * (‖φ u‖ / ρ)^(H+1) := by
  have h := jetEmbedded_tail φ hr hd hd' Δ hΔ D P g hX hw flow ha hp hg u hu J H d hj
  have he : (jetEndpoint (φ u) ∘ g) ∘ Sum.inl = S := funext hS
  have ht : jetCenter ∘ (g ∘ Sum.inl) = T := funext hT
  rw [← jetCenter_coeff,jetCenter_eval,ht] at h
  subst P
  rw [jetTransport_rename,he] at h
  exact h

end Q484.CrystalFull
