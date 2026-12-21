import JU31Frame
import JU31PrecisionMatrix
namespace Q484.Unnumbered

theorem frame_same_matrix_decomposition {I : Type} [DecidableEq I] {E : ℕ} (hE : 0 < E)
    (C Z accelerated F : Matrix I I ℝ) (frame : Z = 1 + F)
    (first : ∀ u v, ∃ a : ℤ, |Z u v - accelerated u v - C u v -
      (2:ℝ)^(100*E) * a| ≤ 1/(2:ℝ)^(100*E))
    (second : ∀ u v, ∃ b : ℤ, |F u v - accelerated u v -
      (2:ℝ)^(20*E) * b| ≤ 1/(2:ℝ)^(19*E)) :
    ∃ G L : Matrix I I ℝ, 1 = C + G + L ∧
      (∀ i j, ∃ a : ℤ, G i j = (2 : ℝ) ^ (4 * E) * a) ∧
      (∀ i j, |L i j| ≤ 1 / (2 : ℝ) ^ (4 * E)) := by
  apply u31_precision_matrix (E := E) C
  intro u v
  exact u31_frame_entry hE (Z := Z u v) (F := F u v)
    (accelerated := accelerated u v) (by rw [frame, Matrix.add_apply])
    (first u v) (second u v)

end Q484.Unnumbered
