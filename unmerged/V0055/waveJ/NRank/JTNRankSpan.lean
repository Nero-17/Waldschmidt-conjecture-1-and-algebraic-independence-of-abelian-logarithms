import JTNRankBasis

namespace Q484.PositiveSection

/- Line 864. Clear denominators of all elements of E, using scalars
from the base field. The affine subring need not contain that field. -/
theorem affineSpanOfDenominators {E : Type} [Field E] (K : Type) [Field K]
    [Algebra K E] (A : Subring E)
    (clearDen : ∀ x : E, ∃ c : K, c ≠ 0 ∧ c • x ∈ A) :
    Submodule.span K (A : Set E) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨c,hc,hx⟩ := clearDen x
  have h := (Submodule.span K (A : Set E)).smul_mem c⁻¹
    (Submodule.subset_span (show c • x ∈ (A : Set E) from hx))
  rwa [inv_smul_smul₀ hc] at h

theorem affineTraceOfDenominators {E : Type} [Field E] (K : Type) [Field K]
    [Algebra K E] [FiniteDimensional K E] (A : Subring E)
    (clearDen : ∀ x : E, ∃ c : K, c ≠ 0 ∧ c • x ∈ A)
    (sections : ℕ → Set E) (h : E) (hh : h ∈ sections 1)
    (mul : ∀ m n x y, x ∈ sections m → y ∈ sections n → x * y ∈ sections (m + n))
    (regular : ∀ x ∈ A, ∃ n : ℕ, h ^ n * x ∈ sections n) :
    ∃ (b : Module.Basis (Fin (Module.finrank K E)) K E) (a : ℕ),
      (∀ i, b i ∈ A) ∧ (∀ i, h ^ a * b i ∈ sections a) ∧
      (∀ i j, h ^ (2 * a) * (b i * b j) ∈ sections (2 * a)) ∧
      ∀ (M : ℕ) (s : E), h ^ M * s ∈ sections M →
        ∀ i, h ^ (M + a) * (b i * s) ∈ sections (M + a) :=
  affineBasisTraceNumerators K A (affineSpanOfDenominators K A clearDen)
    sections h hh mul regular

end Q484.PositiveSection
