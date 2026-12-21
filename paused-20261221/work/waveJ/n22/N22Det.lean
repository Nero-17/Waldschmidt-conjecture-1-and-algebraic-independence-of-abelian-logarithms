import Mathlib

namespace Q484.N22
open Filter Matrix
variable {K : Type*} [Field K] [TopologicalSpace K] [T2Space K]

theorem transport_det_one (P F : ℕ → Matrix (Fin 2) (Fin 2) K)
    (C : Matrix (Fin 2) (Fin 2) K) (hc : C.det ≠ 0)
    (hf : ∀ n, (F n).det = C.det)
    (he : ∀ n, F n * P n = P (n+1) * C)
    (hl : Tendsto (fun n => (P n).det) atTop (nhds 1)) :
    (P 0).det = 1 := by
  have hs : ∀ n, (P n).det = (P 0).det := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have h := congrArg Matrix.det (he n)
      rw [Matrix.det_mul, Matrix.det_mul, hf n, mul_comm (C.det)] at h
      exact (mul_right_cancel₀ hc h.symm).trans ih
  have hconst : Tendsto (fun n => (P n).det) atTop (nhds (P 0).det) :=
    (show Tendsto (fun _ : ℕ => (P 0).det) atTop (nhds (P 0).det) from
      tendsto_const_nhds).congr (fun n => (hs n).symm)
  exact tendsto_nhds_unique hconst hl

theorem inverse_transport_det_one (L : Matrix (Fin 2) (Fin 2) K) (h : L.det = 1) :
    (L⁻¹).det = 1 := by
  simp [Matrix.det_nonsing_inv, h]

end Q484.N22
