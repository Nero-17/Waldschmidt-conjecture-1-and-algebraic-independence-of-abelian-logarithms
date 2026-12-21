import N22Det

open Filter Topology
namespace Q484.N22
variable {K : Type*} [NormedField K]

theorem det_of_alt_similitude (M : Matrix (Fin 2) (Fin 2) K) (q : K)
    (h : M.transpose * !![(0 : K), 1; -1, 0] * M = q • !![(0 : K), 1; -1, 0]) :
    M.det = q := by
  have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 0 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
  rw [Matrix.det_fin_two]
  linear_combination h01

theorem transport_det_one_of_similitude
    (P F : ℕ → Matrix (Fin 2) (Fin 2) K)
    (C : Matrix (Fin 2) (Fin 2) K) (q : K) (hq : q ≠ 0)
    (hC : C.transpose * !![(0 : K), 1; -1, 0] * C = q • !![(0 : K), 1; -1, 0])
    (hF : ∀ n, (F n).transpose * !![(0 : K), 1; -1, 0] * F n =
      q • !![(0 : K), 1; -1, 0])
    (he : ∀ n, F n * P n = P (n+1) * C)
    (hp : Tendsto P atTop (𝓝 1)) : (P 0).det = 1 ∧ ((P 0)⁻¹).det = 1 := by
  have hc := det_of_alt_similitude C q hC
  have hl : Tendsto (fun n => (P n).det) atTop (𝓝 1) := by
    have hcont : Continuous (fun A : Matrix (Fin 2) (Fin 2) K => A.det) := by
      simp only [Matrix.det_fin_two]
      fun_prop
    simpa [Function.comp_def] using (hcont.tendsto 1).comp hp
  have h := transport_det_one P F C (by rw [hc]; exact hq)
    (fun n => (det_of_alt_similitude (F n) q (hF n)).trans hc.symm) he hl
  exact ⟨h, inverse_transport_det_one _ h⟩

end Q484.N22
