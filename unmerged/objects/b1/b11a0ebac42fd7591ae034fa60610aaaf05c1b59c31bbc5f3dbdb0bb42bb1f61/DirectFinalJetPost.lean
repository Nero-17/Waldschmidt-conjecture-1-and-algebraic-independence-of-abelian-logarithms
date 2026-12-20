import Q484.SignedFull.JetTransportProductCoeff
namespace Q484.Signed.Direct
open Q484.CrystalFull Q484.Mixed Q484.Smooth Q484.Arch MvPowerSeries
variable {n : ℕ} {Y K F V : Type} [Fintype Y] [DecidableEq Y] [NormedField K]
  [IsUltrametricDist K] [Field F]
theorem finalJet_post (φ : F →+* K) (x : V → K) (J : ℕ)
    (A : Matrix (JetIndex n J × Y) (JetIndex n J × Y) K)
    (P : Matrix (JetIndex n J × Y) (JetIndex n J × Y) (MvPolynomial V F))
    (B : Y → MvPowerSeries (Fin n) F)
    {ε M : ℝ} (he : 0 ≤ ε) (hm : 0 ≤ M)
    (ha : ∀ i j, ‖A i j - MvPolynomial.eval₂Hom φ x (P i j)‖ ≤ ε)
    (hb : ∀ t (k : Fin n → ℕ), (∑ i, k i) < J → ‖φ (coeff (Finsupp.equivFunOnFinite.symm k) (B t))‖ ≤ M)
    (i j : JetIndex n J × Y) :
    ‖(A * productJet J (fun t k => coeff (Finsupp.equivFunOnFinite.symm k)
      (MvPowerSeries.map φ (B t)))) i j -
      MvPolynomial.eval₂Hom φ x ((P * (productJet J (fun t k =>
        coeff (Finsupp.equivFunOnFinite.symm k) (B t))).map
          (MvPolynomial.C : F →+* MvPolynomial V F)) i j)‖ ≤ ε*M := by
  simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply, MvPolynomial.eval₂Hom_C,
    ← Finset.sum_sub_distrib]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg he hm)
  intro a _
  simp only [productJet, shiftedJet, Matrix.of_apply, globalJetOrder, Equiv.coe_fn_mk]
  split
  · rw [coeff_map, ← sub_mul, norm_mul]
    exact mul_le_mul (ha i a) (hb j.2 _ (lt_of_le_of_lt (Finset.sum_le_sum fun k _ =>
      Nat.sub_le (a.1.val k) (j.1.val k)) a.1.property)) (norm_nonneg _) he
  · simpa using mul_nonneg he hm
#print axioms finalJet_post
end Q484.Signed.Direct

