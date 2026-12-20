import Mathlib

namespace Q484.HeightGrid
variable {K : Type} [NormedField K] [CompleteSpace K]

theorem chosenTotalDiagonal (f : ℕ × ℕ → K) (h : Summable f)
    {g : ℕ → K} {a : K} (row : ∀ i, HasSum (fun j => f (i,j)) (g i))
    (outer : HasSum g a) :
    HasSum (fun n : ℕ => ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, f ij) a := by
  let e : (Σ n : ℕ, Finset.HasAntidiagonal.antidiagonal n) ≃ ℕ × ℕ :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
  have ha : HasSum (f ∘ e) a := by
    rw [Equiv.hasSum_iff e]
    convert h.hasSum using 1
    rw [h.tsum_prod,← outer.tsum_eq]
    exact tsum_congr fun i => (row i).tsum_eq.symm
  apply ha.sigma
  intro n
  convert (hasSum_fintype (fun ij : ↥(Finset.HasAntidiagonal.antidiagonal n) => f ij)) using 1
  all_goals first | rfl | exact (Finset.sum_attach (Finset.HasAntidiagonal.antidiagonal n) f).symm

#print axioms chosenTotalDiagonal
end Q484.HeightGrid
