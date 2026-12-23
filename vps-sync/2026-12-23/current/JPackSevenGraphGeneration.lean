import Mathlib

namespace Q484.PackSeven

theorem n7_graph_generation {K H : Type*} [Field K]
    (A : Ideal (MvPolynomial H K)) :
    Function.Surjective (MvPolynomial.aeval (R := K)
      (fun h : H => Ideal.Quotient.mk A (MvPolynomial.X h))) := by
  have he : MvPolynomial.aeval (R := K)
      (fun h : H => Ideal.Quotient.mk A (MvPolynomial.X h)) =
      Ideal.Quotient.mkₐ K A := by
    apply MvPolynomial.algHom_ext
    intro h
    rw [MvPolynomial.aeval_X] <;> rfl
  rw [he]
  intro y
  obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨P, hP⟩

end Q484.PackSeven
