import Q484.SignedFull.RightLetters
import Q484.HeightGrid.OrbitSampled
namespace Q484.HeightGrid
open Q484.Crystal Q484.Criterion Q484.Readout Q484.Tensor MvPolynomial
variable {I J V X K Ξ D : Type} [Field K] [CharZero K] [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (row col : J → I) (scale : ℕ) (idx : V → Option (MarkIndex I J))
    (base : Ξ → D → Matrix X X K) (coef : Ξ → D → MvPolynomial V K) (S : Finset D)
    {m s : ℕ} (digits : Fin (m*s) × Bool → ℤ → List Ξ) (u : Fin (m*s) × Bool → ℕ → ℤ)

theorem chart_weighted_letters (q : Ξ) :
    (weightedLetters base coef S q).map (chartSubstitution row col scale idx) =
    weightedLetters base (fun l j => chartSubstitution row col scale idx (coef l j)) S q := by
  ext i j : 1
  simp only [weightedLetters, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, chartSubstitution, map_sum, map_mul, aeval_C]
  rfl

theorem chart_sampled_ops (t : Fin (m*s) × Bool) (j : ℕ) :
    (sampledOps (weightedLetters base coef S) digits u t j).map (chartSubstitution row col scale idx) =
    sampledOps (weightedLetters base (fun l j => chartSubstitution row col scale idx (coef l j)) S)
      digits u t j := by
  let φ : MvPolynomial V K →+* MvPolynomial (MarkParam I J) K := (aeval (chartArgument row col scale
    (MvPolynomial.X : MarkParam I J → MvPolynomial (MarkParam I J) K) ∘ idx)).toRingHom
  have mult (A B : Matrix X X (MvPolynomial V K)) : (A * B).map φ = A.map φ * B.map φ := by
    ext i k : 1
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  have h (l : List Ξ) : (l.map (weightedLetters base coef S)).prod.map φ =
      (l.map (weightedLetters base (fun q j => chartSubstitution row col scale idx (coef q j)) S)).prod := by
    induction l with
    | nil =>
      ext i k : 1
      by_cases hik : i = k <;> simp [Matrix.one_apply,hik]
    | cons z l ih =>
      have hz : (weightedLetters base coef S z).map φ = _ :=
        chart_weighted_letters row col scale idx base coef S z
      simp only [List.map_cons,List.prod_cons,mult,ih,hz]
  exact h _

theorem chart_sampled_poly [Fintype (Col I J)] [DecidableEq (Col I J)] (w : Fin (m*s) × Bool → ℕ → K) (c : Fin (m*s) × Bool → Matrix X X K)
    (A : Finset ℕ) (t : Fin (m*s) × Bool) :
    ((∑ j ∈ A, (C (w t j) : MvPolynomial V K) • sampledOps (weightedLetters base coef S)
      digits u t j) + (c t).map C).map (chartSubstitution row col scale idx) =
    (∑ j ∈ A, (C (w t j) : MvPolynomial (MarkParam I J) K) • sampledOps
      (weightedLetters base (fun l j => chartSubstitution row col scale idx (coef l j)) S)
      digits u t j) + (c t).map C := by
  rw [chart_weighted_ops]
  simp only [chart_sampled_ops]
end Q484.HeightGrid
