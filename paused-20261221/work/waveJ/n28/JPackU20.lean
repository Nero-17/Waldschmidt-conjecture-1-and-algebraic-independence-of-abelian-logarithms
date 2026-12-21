import U19Actual

namespace Q484.U20Actual

theorem iota_pair_linearIndependent {G : Type*} [AddCommGroup G]
    (f : G →+ G) (P : G) (hf : f (f P) = -P)
    (hp : ∀ z : ℤ, z • P = 0 → z = 0) :
    LinearIndependent ℤ (![(P, f P), (f P, -P)] : Fin 2 → G × G) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  rw [Fin.sum_univ_two] at hc
  have h : c 0 • P + c 1 • f P = 0 := congrArg Prod.fst hc
  obtain ⟨h0,h1⟩ := Q484.U19Actual.iota_integral_relation f P hf hp (c 0) (c 1) h
  fin_cases j
  · exact h0
  · exact h1

end Q484.U20Actual
