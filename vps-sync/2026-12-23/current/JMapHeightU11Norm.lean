import Q484.Quant.Corollary
namespace Q484.Quant
open MvPolynomial
theorem u11_norm {ι K L : Type} [Fintype ι] [Field K] [CharZero K]
    [FiniteDimensional ℚ K] [Field L] [CharZero L] [IsAlgClosure ℚ L]
    [Fintype (K →ₐ[ℚ] L)] (ec : L →+* ℂ) {d r : ℕ}
    (hd : Module.finrank ℚ K ≤ d) (f : MvPolynomial ι K) (H : ℝ)
    (hf : f ≠ 0) (hr : f.totalDegree ≤ r) (hH : 2 ≤ H)
    (hw : ∀ m ∈ f.support, WeilHeightLE (f.coeff m) H d) :
    ∃ (D : ℕ) (q : MvPolynomial ι ℤ), D ≠ 0 ∧ q ≠ 0 ∧ q.totalDegree ≤ d * r ∧
      (∀ m, |(q.coeff m : ℝ)| ≤ H ^ (normHeightExponent (Fintype.card ι) r d)) ∧
      MvPolynomial.map (algebraMap ℤ L) q =
        ∏ σ : K →ₐ[ℚ] L, MvPolynomial.map σ.toRingHom (C (D : K) * f) ∧
      ∀ {M : Type} [Field M] (e : L →+* M) (l : ι → M),
        eval l (MvPolynomial.map (algebraMap ℤ M) q) =
          ∏ σ : K →ₐ[ℚ] L, eval l (MvPolynomial.map (e.comp σ.toRingHom) (C (D : K) * f)) := by
  classical
  have hcard : Fintype.card (K →ₐ[ℚ] L) ≤ d := by
    letI : IsAlgClosed L := IsAlgClosure.isAlgClosed ℚ
    rw [← Nat.card_eq_fintype_card, ← Field.finSepDegree_eq_of_isAlgClosed ℚ K L]
    exact (Field.finSepDegree_le_finrank ℚ K).trans hd
  obtain ⟨D,hD,hg,hdeg,hi,hbound⟩ := clearForNorm f hf hr hH hw
  let g := C (D : K) * f
  obtain ⟨q,hq,hqd,hmap⟩ := conjugateProduct_integer (L := L) g hg hi hd hdeg
  refine ⟨D,q,hD,hq,hqd,?_,hmap,?_⟩
  · intro m
    rw [← conjugateProduct_coeff_abs ec q g hmap m]
    exact hbound (fun σ : K →ₐ[ℚ] L => ec.comp σ.toRingHom) hcard m
  · intro M inst e l
    exact conjugateProduct_eval e l q g hmap
end Q484.Quant
