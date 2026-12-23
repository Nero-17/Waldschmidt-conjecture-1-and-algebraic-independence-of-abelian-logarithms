import Q484.Quant.Corollary
namespace Q484.Quant
open MvPolynomial

theorem n16_height {ι K L : Type} [Fintype ι] [Field K] [CharZero K]
    [FiniteDimensional ℚ K] [Field L] [CharZero L] [IsAlgClosure ℚ L]
    [Fintype (K →ₐ[ℚ] L)] (ec : L →+* ℂ) {r d : ℕ}
    (hd : Module.finrank ℚ K ≤ d) (f : MvPolynomial ι K) (H : ℝ)
    (hf : f ≠ 0) (hr : f.totalDegree ≤ r) (hH : 2 ≤ H)
    (hw : ∀ m ∈ f.support, WeilHeightLE (f.coeff m) H d) :
    ∃ (D : ℕ) (q : MvPolynomial ι ℤ),
      D ≠ 0 ∧ MvPolynomial.map (algebraMap ℤ L) q =
        ∏ σ : K →ₐ[ℚ] L, MvPolynomial.map σ.toRingHom (C (D : K) * f) ∧
      q ≠ 0 ∧ q.totalDegree ≤ d*r ∧
      (∀ m, |(q.coeff m : ℝ)| ≤ H ^ normHeightExponent (Fintype.card ι) r d) ∧
      q + q ≠ 0 ∧ (q + q).totalDegree ≤ d*r ∧
      (∀ m, |((q + q).coeff m : ℝ)| ≤ H ^ (normHeightExponent (Fintype.card ι) r d + 1)) := by
  classical
  have hcard : Fintype.card (K →ₐ[ℚ] L) ≤ d := by
    letI : IsAlgClosed L := IsAlgClosure.isAlgClosed ℚ
    rw [← Nat.card_eq_fintype_card, ← Field.finSepDegree_eq_of_isAlgClosed ℚ K L]
    exact (Field.finSepDegree_le_finrank ℚ K).trans hd
  obtain ⟨D,hD,hg,hdeg,hi,hbound⟩ := clearForNorm f hf hr hH hw
  let g := C (D : K) * f
  obtain ⟨q,hq,hqd,hmap⟩ := conjugateProduct_integer (L := L) g hg hi hd hdeg
  have hb : ∀ m, |(q.coeff m : ℝ)| ≤ H ^ normHeightExponent (Fintype.card ι) r d := by
    intro m
    rw [← conjugateProduct_coeff_abs ec q g hmap m]
    exact hbound (fun σ : K →ₐ[ℚ] L => ec.comp σ.toRingHom) hcard m
  refine ⟨D,q,hD,hmap,hq,hqd,hb,?_,?_,?_⟩
  · rw [← two_mul]
    exact mul_ne_zero (by norm_num) hq
  · exact (totalDegree_add _ _).trans (max_le hqd hqd)
  · intro m
    rw [MvPolynomial.coeff_add, Int.cast_add, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2),
      pow_succ, mul_comm (H ^ _)]
    exact mul_le_mul hH (hb m) (abs_nonneg _) (by linarith)
#print axioms n16_height
end Q484.Quant
