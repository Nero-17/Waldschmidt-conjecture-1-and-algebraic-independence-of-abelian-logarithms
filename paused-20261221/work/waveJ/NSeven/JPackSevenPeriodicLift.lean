import JPackSevenCubeCut
namespace Q484.PackSeven

theorem cube_periodic_shift {d : ℕ} (F G : (Fin d → ℝ) → ℂ)
    (hp : ∀ i ω, Function.Periodic (coordSlice F i ω * coordSlice G i ω) 1)
    (x : Fin d → ℝ) (m : Fin d → ℤ) :
    F (fun i => x i + (m i : ℝ)) * G (fun i => x i + (m i : ℝ)) = F x * G x := by
  classical
  let y := fun (s : Finset (Fin d)) (i : Fin d) =>
    if i ∈ s then x i + (m i : ℝ) else x i
  have h (s : Finset (Fin d)) : F (y s) * G (y s) = F x * G x := by
    induction s using Finset.induction_on with
    | empty => simp [y]
    | @insert i s hi ih =>
      have he : y (insert i s) = Function.update (y s) i (x i + (m i : ℝ)) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [y]
        · simp [y, hj, Function.update_of_ne hj]
      have h0 : Function.update (y s) i (x i) = y s := by
        have hy : y s i = x i := by simp [y,hi]
        rw [← hy, Function.update_eq_self]
      have hper := (hp i (y s)).zsmul (m i) (x i)
      simp only [Pi.mul_apply, coordSlice, zsmul_eq_mul, mul_one, h0] at hper
      rw [he]
      exact hper.trans ih
  simpa [y] using h Finset.univ

end Q484.PackSeven
