import Q484.SignedFull.RightSlice
import Q484.Tensor.SliceMatrix

namespace Q484.HeightGrid
open Q484.Crystal Q484.Criterion Q484.Readout Q484.Tensor MvPolynomial
noncomputable section
variable {I J V X F Z W Y : Type} [Field F] [CharZero F] [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] (r : ℕ)
    (row col : J → I) (scale : ℕ) (u : V → Option (MarkIndex I J))

theorem chart_weighted_ops {A : Type} (op : Z → A → Matrix X X (MvPolynomial V F))
    (w : Z → A → F) (c : Z → Matrix X X F) (S : Finset A) (t : Z) :
    ((∑ j ∈ S, (C (w t j) : MvPolynomial V F) • op t j) + (c t).map C).map
       (chartSubstitution row col scale u) =
    (∑ j ∈ S, (C (w t j) : MvPolynomial (MarkParam I J) F) •
       (op t j).map (chartSubstitution row col scale u)) + (c t).map C := by
  ext i j : 1
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, chartSubstitution, map_add, map_sum, map_mul, aeval_C]
  rfl

end
end Q484.HeightGrid

