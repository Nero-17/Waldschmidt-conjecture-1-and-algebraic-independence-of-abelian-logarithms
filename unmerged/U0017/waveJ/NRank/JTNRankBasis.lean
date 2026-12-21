import JQNRankRegular

namespace Q484.PositiveSection

/- Manuscript line 864. A is the image of the affine coordinate ring
in the finite function field extension E/K. It need not contain K.
The graded section spaces are viewed in a fixed rational frame.
Spanning and individual pole clearing are geometric inputs.
The basis and pole order below are fixed before M and the section. -/
theorem affineBasisTraceNumerators {E : Type} [Field E] (K : Type) [Field K]
    [Algebra K E] [FiniteDimensional K E] (A : Subring E)
    (hspan : Submodule.span K (A : Set E) = ⊤)
    (sections : ℕ → Set E) (h : E) (hh : h ∈ sections 1)
    (mul : ∀ m n x y, x ∈ sections m → y ∈ sections n → x * y ∈ sections (m + n))
    (regular : ∀ x ∈ A, ∃ n : ℕ, h ^ n * x ∈ sections n) :
    ∃ (b : Module.Basis (Fin (Module.finrank K E)) K E) (a : ℕ),
      (∀ i, b i ∈ A) ∧ (∀ i, h ^ a * b i ∈ sections a) ∧
      (∀ i j, h ^ (2 * a) * (b i * b j) ∈ sections (2 * a)) ∧
      ∀ (M : ℕ) (s : E), h ^ M * s ∈ sections M →
        ∀ i, h ^ (M + a) * (b i * s) ∈ sections (M + a) := by
  obtain ⟨b,hb⟩ := regularBasisOfAffineSpan K A hspan
  obtain ⟨a,ha⟩ := basisTraceNumerators b sections h hh mul (fun i => regular _ (hb i))
  exact ⟨b,a,hb,ha⟩

/-- Apply the mixed product statement to an unnormalized global section.
Trace descent to the normal base is a separate step. -/
theorem affineBasisGlobalSection {E : Type} [Field E] (K : Type) [Field K]
    [Algebra K E] [FiniteDimensional K E] (A : Subring E)
    (hspan : Submodule.span K (A : Set E) = ⊤)
    (sections : ℕ → Set E) (h : E) (hh : h ∈ sections 1) (hne : h ≠ 0)
    (mul : ∀ m n x y, x ∈ sections m → y ∈ sections n → x * y ∈ sections (m + n))
    (regular : ∀ x ∈ A, ∃ n : ℕ, h ^ n * x ∈ sections n) :
    ∃ (b : Module.Basis (Fin (Module.finrank K E)) K E) (a : ℕ),
      (∀ i, b i ∈ A) ∧ (∀ i, h ^ a * b i ∈ sections a) ∧
      (∀ i j, h ^ (2 * a) * (b i * b j) ∈ sections (2 * a)) ∧
      ∀ (M : ℕ) (s : E), s ∈ sections M →
        ∀ i, h ^ (M + a) * (b i * (s / h ^ M)) ∈ sections (M + a) := by
  obtain ⟨b,a,hb,ha,gram,mixed⟩ :=
    affineBasisTraceNumerators K A hspan sections h hh mul regular
  refine ⟨b,a,hb,ha,gram,?_⟩
  intro M s hs
  apply mixed M (s / h ^ M)
  rw [mul_div_cancel₀ _ (pow_ne_zero M hne)]
  exact hs

end Q484.PositiveSection
