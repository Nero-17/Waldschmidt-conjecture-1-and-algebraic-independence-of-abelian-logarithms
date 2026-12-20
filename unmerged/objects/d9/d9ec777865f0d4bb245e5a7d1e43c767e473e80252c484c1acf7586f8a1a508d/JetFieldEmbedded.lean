import Q484.CrystalFull.JetEmbedded

namespace Q484.CrystalFull
open MvPowerSeries
variable {ι σ F K : Type*} [Field F] [CharZero F] [Field K] [CharZero K]

theorem jetEval_rename (φ : F →+* K) (g : HorizontalCoordinates ι → MvPowerSeries (Option σ) K)
    (P : MvPolynomial Bool F) :
    jetEval φ g (MvPolynomial.rename Sum.inr P) = jetEval φ (g ∘ Sum.inr) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [jetEval]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp]
    simp [jetEval]

theorem jetEval_X (φ : F →+* K) (g : HorizontalCoordinates ι → MvPowerSeries (Option σ) K)
    (i : HorizontalCoordinates ι) : jetEval φ g (MvPolynomial.X i) = g i := by simp [jetEval]

theorem jetEval_C (φ : F →+* K) (g : HorizontalCoordinates ι → MvPowerSeries (Option σ) K)
    (a : F) : jetEval φ g (MvPolynomial.C a) = C (φ a) := by simp [jetEval]

variable [Fintype ι]
set_option maxHeartbeats 1000000 in
theorem jetEval_horizontalField (φ : F →+* K) (α β halfA thirdAβ base : MvPolynomial Bool F)
    (g : HorizontalCoordinates ι → MvPowerSeries (Option σ) K)
    (hu : pderiv none (g (.inr false)) = 1)
    (hw : pderiv none (g (.inr true)) = jetEval φ (g ∘ Sum.inr) base)
    (hx : ∀ a, pderiv none (g (.inl (a,0))) =
      jetEval φ (g ∘ Sum.inr) β * g (.inl (a,1)) * g (.inl (a,2)) -
      2 * jetEval φ (g ∘ Sum.inr) β * g (.inl (a,0)) ^ 2 -
      2 * jetEval φ (g ∘ Sum.inr) α * g (.inl (a,0)) +
      jetEval φ (g ∘ Sum.inr) thirdAβ)
    (hy : ∀ a, pderiv none (g (.inl (a,1))) =
      jetEval φ (g ∘ Sum.inr) β *
      (6 * g (.inl (a,0)) ^ 2 - jetEval φ (g ∘ Sum.inr) halfA) * g (.inl (a,2)) -
      (3 * jetEval φ (g ∘ Sum.inr) α +
       3 * jetEval φ (g ∘ Sum.inr) β * g (.inl (a,0))) * g (.inl (a,1)))
    (hb : ∀ a, pderiv none (g (.inl (a,2))) =
      (jetEval φ (g ∘ Sum.inr) β * g (.inl (a,0)) -
       jetEval φ (g ∘ Sum.inr) α) * g (.inl (a,2)) -
       jetEval φ (g ∘ Sum.inr) β * g (.inl (a,1)) * C (φ (2:F)⁻¹)) :
    ∀ i, pderiv none (g i) = jetEval φ g
      (polynomialField (horizontalField α β halfA thirdAβ base) (MvPolynomial.X i)) := by
  intro i
  rw [polynomialField_X]
  rcases i with ⟨a,i⟩ | i
  · fin_cases i <;> simp only [horizontalField,map_mul,map_sub,map_add,map_pow,map_ofNat,jetEval_rename,jetEval_X,jetEval_C]
    · exact hx a
    · exact hy a
    · exact hb a
  · cases i <;> simp [horizontalField,hu,hw,jetEval_rename,jetEval_X,jetEval_C]

end Q484.CrystalFull


