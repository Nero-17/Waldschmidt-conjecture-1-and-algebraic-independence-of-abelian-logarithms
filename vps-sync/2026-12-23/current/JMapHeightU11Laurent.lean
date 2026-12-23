import Mathlib
namespace Q484.Sampling

/-- The same integral translation clears every negative Laurent exponent.
Its character value is a common unit, independent of the row. -/
theorem u11Laurent {I J K : Type} [Fintype I] [Fintype J] [CommGroup K]
    (e : I → J → ℤ) (y : J → K) :
    ∃ (s : J → ℕ) (p : I → J → ℕ), (∀ i j, (p i j : ℤ) = e i j + s j) ∧
      ∀ i, (∏ j, y j ^ p i j) = (∏ j, y j ^ e i j) * (∏ j, y j ^ s j) := by
  classical
  let s : J → ℕ := fun j => Finset.univ.sup (fun i => (-(e i j)).toNat)
  have hs (i : I) (j : J) : 0 ≤ e i j + (s j : ℤ) := by
    have h : (-(e i j)).toNat ≤ s j :=
      Finset.le_sup (f := fun r => (-(e r j)).toNat) (Finset.mem_univ i)
    omega
  refine ⟨s,fun i j => (e i j + (s j : ℤ)).toNat,fun i j => Int.toNat_of_nonneg (hs i j),?_⟩
  intro i
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  change y j ^ (e i j + (s j : ℤ)).toNat = _
  rw [← zpow_natCast,Int.toNat_of_nonneg (hs i j),zpow_add,zpow_natCast]
end Q484.Sampling
