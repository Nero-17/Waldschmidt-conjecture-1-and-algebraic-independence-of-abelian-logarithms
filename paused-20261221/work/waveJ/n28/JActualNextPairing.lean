import JActualTransport

open Filter Topology
namespace Q484.N22
variable {K : Type*} [NormedField K]

theorem similitude_of_column_pairing (M : Matrix (Fin 2) (Fin 2) K) (q : K)
    (h : M 0 0 * M 1 1 - M 1 0 * M 0 1 = q) :
    M.transpose * !![(0 : K),1;-1,0] * M = q • !![(0 : K),1;-1,0] := by
  subst q
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem transport_of_column_pairing
    (P F : ℕ → Matrix (Fin 2) (Fin 2) K)
    (C : Matrix (Fin 2) (Fin 2) K) (q : K) (hq : q ≠ 0)
    (hC : C 0 0 * C 1 1 - C 1 0 * C 0 1 = q)
    (hF : ∀ n, F n 0 0 * F n 1 1 - F n 1 0 * F n 0 1 = q)
    (he : ∀ n, F n * P n = P (n+1) * C)
    (hp : Tendsto P atTop (𝓝 1)) : (P 0).det = 1 ∧ ((P 0)⁻¹).det = 1 :=
  transport_det_one_of_similitude P F C q hq (similitude_of_column_pairing C q hC)
    (fun n => similitude_of_column_pairing (F n) q (hF n)) he hp

end Q484.N22
