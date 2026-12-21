import Q484.Charts25.Character

namespace Q484.PositiveSection

variable {K E J : Type} [Field K] [Field E] [Algebra K E] [Fintype J]

/-- A regular basis has one pole-clearing exponent for the whole family. -/
theorem commonBasisPoleOrder (b : Module.Basis J K E)
    (sections : ℕ → Set E) (h : E)
    (raise : ∀ n y, y ∈ sections n → h * y ∈ sections (n + 1))
    (regular : ∀ i, ∃ n : ℕ, h ^ n * b i ∈ sections n) :
    ∃ a : ℕ, ∀ i, h ^ a * b i ∈ sections a := by
  classical
  choose n hn using regular
  refine ⟨Finset.univ.sup n, ?_⟩
  intro i
  have hle : n i ≤ Finset.univ.sup n :=
    Finset.le_sup (f := n) (Finset.mem_univ i)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [hd]
  clear hd hle
  induction d with
  | zero => simpa using hn i
  | succ d ih =>
    change h ^ ((n i + d) + 1) * b i ∈ sections ((n i + d) + 1)
    rw [pow_succ', mul_assoc]
    exact raise (n i + d) _ ih

/-- Apply the same exponent to all mixed products and to the Gram entries. -/
theorem basisTraceNumerators (b : Module.Basis J K E)
    (sections : ℕ → Set E) (h : E)
    (hh : h ∈ sections 1)
    (mul : ∀ m n x y, x ∈ sections m → y ∈ sections n → x * y ∈ sections (m + n))
    (regular : ∀ i, ∃ n : ℕ, h ^ n * b i ∈ sections n) :
    ∃ a : ℕ, (∀ i, h ^ a * b i ∈ sections a) ∧
      (∀ i j, h ^ (2 * a) * (b i * b j) ∈ sections (2 * a)) ∧
      ∀ (M : ℕ) (s : E), h ^ M * s ∈ sections M →
        ∀ i, h ^ (M + a) * (b i * s) ∈ sections (M + a) := by
  have raise : ∀ n y, y ∈ sections n → h * y ∈ sections (n + 1) := by
    intro n y hy
    rw [mul_comm]
    exact mul n 1 y h hy hh
  obtain ⟨a,ha⟩ := commonBasisPoleOrder b sections h raise regular
  refine ⟨a,ha,?_,?_⟩
  · intro i j
    rw [two_mul, pow_add, mul_mul_mul_comm]
    exact mul a a _ _ (ha i) (ha j)
  · intro M s hs i
    rw [pow_add, mul_comm (b i) s, mul_mul_mul_comm]
    exact mul M a _ _ hs (ha i)

end Q484.PositiveSection
