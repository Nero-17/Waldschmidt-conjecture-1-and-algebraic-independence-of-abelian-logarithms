import JSTorArch
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
variable {K L : Type} [Field K] [Field L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (N : ℕ)
    [Fintype (fwPointKernel A s N)]

theorem fwArchBad_real_rate {Idx : Type} (b : Idx → (Over.mk s ⟶ A.variety))
    (height : Idx → (Over.mk s ⟶ A.variety) → ℝ)
    {g : ℕ} (hg : 1 ≤ g) (hn : 0 < N) {C : ℝ} (hc : 0 ≤ C)
    (size : Fintype.card (fwPointKernel A s N) = N ^ (2 * g))
    (cover : ∀ j, ∃ T : Finset (Over.mk s ⟶ A.variety),
      (∀ x : Over.mk s ⟶ A.variety, x ^ N = b j ^ N →
        height j x ≤ 1 / (N : ℝ) → x ∈ T) ∧
      (T.card : ℝ) ≤ C * (N : ℝ) ^ (2 * (g - 1))) :
    ∃ P : ℕ, (∀ j, (fwArchBad A s N (b j) (height j)).card ≤ P) ∧
      (P : ℝ) / Fintype.card (fwPointKernel A s N) ≤ C / (N : ℝ) ^ 2 := by
  refine fwArchBad_bound A s N b height (C / (N : ℝ) ^ 2)
    (div_nonneg hc (sq_nonneg _)) ?_
  intro j
  obtain ⟨T, ht, hcard⟩ := cover j
  refine ⟨T, ht, hcard.trans (le_of_eq ?_)⟩
  have hn' : (0 : ℝ) < N := by exact_mod_cast hn
  rw [size, Nat.cast_pow, show 2 * g = 2 * (g - 1) + 2 by omega, pow_add]
  field_simp

end Q484.Local
