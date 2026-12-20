import DensityActual

namespace Q484.JointCrystal
open Q484.Geometry Q484.Height WeierstrassCurve.Affine
variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L] [Algebra K L]
  [DecidableEq K] [DecidableEq L] (W : WeierstrassCurve.Affine K)
local notation "El" => Point (W.baseChange L)

theorem cm_end_annihilator_zero (P : I → W.Point)
    {C : Type*} [Field C] [CharZero C]
    {A : Type} [AddCommGroup A] [Module C (TensorProduct ℤ ℚ A)]
    (receive : El →+ A)
    (indep : LinearIndependent C (fun i => Q484.Rank.rationalTensor A
      (receive (weierstrassBasePoint W L (P i)))))
    (f : (I → El) →+ (I → El))
    (cm : ∀ j i : I, ∃ c : C,
      (∀ z : El, Q484.Rank.rationalTensor A (receive (f (Pi.single i z) j)) =
        c • Q484.Rank.rationalTensor A (receive z)) ∧
      (c = 0 → ∀ z : El, f (Pi.single i z) j = 0))
    (kill : f (fun i => weierstrassBasePoint W L (P i)) = 0) : f = 0 := by
  apply AddMonoidHom.ext
  intro x
  funext j
  let row : (I → El) →+ El :=
    { toFun := fun v => f v j
      map_zero' := by simp
      map_add' := by intros; simp }
  have hz : row = 0 := by
    apply cm_no_nonzero_row_killing_multiple W P receive indep row (cm j) 1 Nat.zero_lt_one
    rw [one_smul]
    exact congrFun kill j
  exact DFunLike.congr_fun hz x

end Q484.JointCrystal
