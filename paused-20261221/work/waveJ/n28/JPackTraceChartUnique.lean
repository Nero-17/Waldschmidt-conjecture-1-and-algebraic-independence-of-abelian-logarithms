import JPackN26
namespace Q484.N26
open Matrix
variable {K : Type*} [Field K]

theorem trace_chart_unique (X Y : Matrix (Fin 2) (Fin 2) K)
    (ht : X.trace = Y.trace) (hd : X.det = Y.det)
    (h00 : X 0 0 = Y 0 0) (h01 : X 0 1 = Y 0 1) (hne : X 0 1 ≠ 0) :
    X = Y := by
  obtain ⟨hx11,hxp⟩ := (trace_det_elimination X Y.trace Y.det).mp ⟨ht,hd⟩
  obtain ⟨hy11,hyp⟩ := (trace_det_elimination Y Y.trace Y.det).mp ⟨rfl,rfl⟩
  have h11 : X 1 1 = Y 1 1 := by rw [hx11,hy11,h00]
  have h10 : X 1 0 = Y 1 0 := by
    apply mul_left_cancel₀ hne
    rw [hxp,h00,h01,hyp]
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

theorem trace_chart_exists_unique (p count : ℕ) (a b : K) (hb : b ≠ 0) :
    ∃! X : Matrix (Fin 2) (Fin 2) K,
      X.trace = (p : K) + 1 - (count : K) ∧ X.det = (p : K) ∧ X 0 0 = a ∧ X 0 1 = b := by
  obtain ⟨X,hX⟩ := frobenius_chart p count a b hb
  refine ⟨X,hX,?_⟩
  rintro Y ⟨ht,hd,h00,h01⟩
  exact trace_chart_unique Y X (ht.trans hX.1.symm) (hd.trans hX.2.1.symm)
    (h00.trans hX.2.2.1.symm) (h01.trans hX.2.2.2.symm) (h01.symm ▸ hb)

end Q484.N26
