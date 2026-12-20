import Q484.Compression.ChainOutput
import Mathlib.LinearAlgebra.Matrix.Rank

namespace Q484.Compression.JKTreeBasis

variable {I E : Type*} [Fintype I] [DecidableEq I]

def run (step : ℕ → Matrix I I ℂ) (input : Matrix I E ℂ) : ℕ → Matrix I E ℂ
  | 0 => input
  | n + 1 => step n * run step input n

theorem basis_chain (D B main corr : ℕ → Matrix I I ℂ)
    (inv : ∀ n, D n * B n = 1) (rev : ∀ n, B n * D n = 1)
    (out : Matrix E I ℂ) (input : Matrix I E ℂ) (n : ℕ) :
    out * run (fun j => D (j+1) * main j * B j + corr j) input n =
      (out * D n) * run (fun j => main j + B (j+1) * corr j * D j) (B 0 * input) n := by
  have h : ∀ k, run (fun j => D (j+1) * main j * B j + corr j) input k =
      D k * run (fun j => main j + B (j+1) * corr j * D j) (B 0 * input) k := by
    intro k
    induction k with
    | zero => simp only [run, ← Matrix.mul_assoc, inv, Matrix.one_mul]
    | succ k ih =>
      rw [run, run, ih]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      simp only [← Matrix.mul_assoc (B k) (D k), ← Matrix.mul_assoc (D (k+1)) (B (k+1)),
        inv, rev, Matrix.one_mul]
  rw [h, Matrix.mul_assoc]

theorem correction_rank (D B : ℕ → Matrix I I ℂ) (inv : ∀ n, D n * B n = 1)
    (corr : Matrix I I ℂ) (j : ℕ) :
    (B (j+1) * corr * D j).rank = corr.rank := by
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · have eq : D (j+1) * (B (j+1) * corr * D j) * B j = corr := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, inv, Matrix.one_mul,
        Matrix.mul_assoc, inv, Matrix.mul_one]
    calc
      corr.rank = (D (j+1) * (B (j+1) * corr * D j) * B j).rank := congrArg Matrix.rank eq.symm
      _ ≤ _ := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end Q484.Compression.JKTreeBasis
