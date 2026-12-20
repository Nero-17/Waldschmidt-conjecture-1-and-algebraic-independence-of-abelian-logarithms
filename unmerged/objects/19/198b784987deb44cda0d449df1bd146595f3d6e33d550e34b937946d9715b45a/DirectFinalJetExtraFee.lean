import Q484.SignedFull.DirectFinalJetExtra

namespace Q484.Signed.Direct
open Q484.Crystal Q484.Mixed MvPowerSeries
variable {R K Y : Type} [CommSemiring R] [NormedField K] [IsUltrametricDist K]
  {n L : ℕ} {A B : ℝ}

theorem jetConvolution_fee (ψ : R →+* K) (a b : Y → (Fin n → ℕ) → R)
    (ha : ∀ t m, (∑ k, m k) < L → ‖ψ (a t m)‖ ≤ A)
    (hb : ∀ t m, (∑ k, m k) < L → ‖ψ (b t m)‖ ≤ B)
    (t : Y) (m : Fin n → ℕ) (hm : (∑ k, m k) < L) :
    ‖ψ (jetConvolution (a t) (b t) m)‖ ≤ A * B := by
  have hA := (norm_nonneg _).trans (ha t m hm)
  have hB := (norm_nonneg _).trans (hb t m hm)
  rw [jetConvolution, map_sum]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hA hB)
  intro i hi
  rw [map_mul, norm_mul]
  exact mul_le_mul
    (ha t (m-i) (lt_of_le_of_lt (Finset.sum_le_sum fun k _ => Nat.sub_le (m k) (i k)) hm))
    (hb t i (lt_of_le_of_lt (Finset.sum_le_sum fun k _ => (Finset.mem_Iic.mp hi) k) hm))
    (norm_nonneg _) hA

variable {I J F V : Type} [Field F]

theorem finalJetExtra_fee (φ : F →+* K) (z : V → K) (e : Fin n ≃ Col I J)
    (x : Y → F) (r : Y → ℕ) (tor : Y → (Fin n → ℕ) → MvPolynomial V F)
    (ha : ∀ t (m : Fin n → ℕ), (∑ k, m k) < L →
      ‖coeff (Finsupp.equivFunOnFinite.symm m) (finalScalarSeries e (φ (x t)) (r t))‖ ≤ A)
    (hb : ∀ t m, (∑ k, m k) < L → ‖MvPolynomial.eval₂Hom φ z (tor t m)‖ ≤ B)
    (t : Y) (m : Fin n → ℕ) (hm : (∑ k, m k) < L) :
    ‖MvPolynomial.eval₂Hom φ z (finalJetExtra e (x t) (r t) (tor t) m)‖ ≤ A * B := by
  apply jetConvolution_fee (MvPolynomial.eval₂Hom φ z)
    (fun y i => finalScalarPolynomial V e (x y) (r y) (Finsupp.equivFunOnFinite.symm i))
    tor _ hb t m hm
  intro y i hi
  rw [finalScalarPolynomial_eval]
  exact ha y i hi

#print axioms jetConvolution_fee
#print axioms finalJetExtra_fee
end Q484.Signed.Direct
