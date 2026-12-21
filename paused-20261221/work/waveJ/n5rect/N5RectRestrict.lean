import Mathlib.Data.Matrix.Mul

namespace Q484.N5Rect

variable {R I J K A B : Type*} [Semiring R] [Fintype J]

/-- Restrict the input and output labels of a factored station.
The intermediate register retains its full index set. -/
theorem restrict_station_mul (L : Matrix I J R) (M : Matrix J K R)
    (rows : A → I) (cols : B → K) :
    (L * M).submatrix rows cols =
      L.submatrix rows id * M.submatrix id cols := by
  ext i k
  change (L * M) (rows i) (cols k) = _
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rfl

/-- A station correction still factors through the same register after restriction. -/
theorem restrict_station_factor (T : Matrix I K R)
    (L : Matrix I J R) (M : Matrix J K R) (h : T = L * M)
    (rows : A → I) (cols : B → K) :
    ∃ (U : Matrix A J R) (V : Matrix J B R), T.submatrix rows cols = U * V := by
  subst T
  exact ⟨_, _, restrict_station_mul L M rows cols⟩

end Q484.N5Rect
