import JTHeightPreimage

open AlgebraicGeometry MvPolynomial

namespace Q484.Height.SegreChart

theorem residue_product_ne_zero_iff {R L : Type*} [CommRing R] [Field L]
    (φ : R →+* L) (u v : R) :
    φ (u * v) ≠ 0 ↔ φ u ≠ 0 ∧ φ v ≠ 0 := by
  rw [map_mul, mul_ne_zero_iff]

theorem residue_product_basicOpen_iff {R L : Type*} [CommRing R] [Field L]
    (x : PrimeSpectrum R) (φ : R →+* L) (hφ : RingHom.ker φ = x.asIdeal)
    (u v : R) :
    x ∈ PrimeSpectrum.basicOpen (u * v) ↔ φ u ≠ 0 ∧ φ v ≠ 0 := by
  change u * v ∉ x.asIdeal ↔ _
  rw [← hφ]
  exact residue_product_ne_zero_iff φ u v

variable {I J : Type} (K : Type) [Field K] (a : I) (b : J) [DecidableEq I] [DecidableEq J]

set_option backward.isDefEq.respectTransparency false in
theorem chartSpec_preimage_X_inter (p q : {ij : I × J // ij ≠ (a,b)}) :
    (chartSpec K a b) ⁻¹'
      (SetLike.coe (PrimeSpectrum.basicOpen (X p : MvPolynomial _ K)) ∩
       SetLike.coe (PrimeSpectrum.basicOpen (X q : MvPolynomial _ K))) =
      (SetLike.coe (PrimeSpectrum.basicOpen (if h : p.val.1 = a then 1 else X (Sum.inl ⟨p.val.1, h⟩) : MvPolynomial ({i : I // i ≠ a} ⊕ {j : J // j ≠ b}) K)) ∩
       SetLike.coe (PrimeSpectrum.basicOpen (if h : q.val.1 = a then 1 else X (Sum.inl ⟨q.val.1, h⟩) : MvPolynomial ({i : I // i ≠ a} ⊕ {j : J // j ≠ b}) K))) ∩
      (SetLike.coe (PrimeSpectrum.basicOpen (if h : p.val.2 = b then 1 else X (Sum.inr ⟨p.val.2, h⟩) : MvPolynomial ({i : I // i ≠ a} ⊕ {j : J // j ≠ b}) K)) ∩
       SetLike.coe (PrimeSpectrum.basicOpen (if h : q.val.2 = b then 1 else X (Sum.inr ⟨q.val.2, h⟩) : MvPolynomial ({i : I // i ≠ a} ⊕ {j : J // j ≠ b}) K))) := by
  rw [Set.preimage_inter, chartSpec_preimage_X K a b p, chartSpec_preimage_X K a b q]
  ext x
  simp only [Set.mem_inter_iff]
  exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩,
    fun h => ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩⟩

end Q484.Height.SegreChart
