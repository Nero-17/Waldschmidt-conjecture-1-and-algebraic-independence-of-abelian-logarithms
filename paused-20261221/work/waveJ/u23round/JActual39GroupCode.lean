import JActual39Equations
namespace Q484.Main
open MvPolynomial
open scoped Classical
noncomputable section

structure Actual39Polynomial (σ : Type) where
  support : Finset (σ →₀ ℕ)
  values : ↥support → ℤ × ℕ

def actual39_pack {σ : Type} (f : MvPolynomial σ ℚ) : Actual39Polynomial σ :=
  ⟨f.support, fun d => ((f.coeff d.val).num, (f.coeff d.val).den)⟩

def actual39_unpack {σ : Type} (c : Actual39Polynomial σ) : MvPolynomial σ ℚ :=
  ∑ d ∈ c.support.attach, monomial d.val (((c.values d).1 : ℚ) / ((c.values d).2 : ℚ))

theorem actual39_unpack_pack {σ : Type} (f : MvPolynomial σ ℚ) :
    actual39_unpack (actual39_pack f) = f := by
  unfold actual39_unpack actual39_pack
  simp only [Rat.num_div_den]
  conv_rhs => rw [MvPolynomial.as_sum f, ← Finset.sum_attach]

/-- Each chart or graph may have its own number of variables. -/
theorem actual39_group_code {a o m : ℕ} (na : Fin a → ℕ) (no : Fin o → ℕ)
    (ng : Fin m → ℕ)
    (charts : ∀ i, MvPolynomial (Fin (na i)) ℚ)
    (operations : ∀ i, MvPolynomial (Fin (no i)) ℚ)
    (points : ∀ i, Fin (ng i) → ℚ) :
    ∃ (c : ∀ i, Actual39Polynomial (Fin (na i)))
      (g : ∀ i, Actual39Polynomial (Fin (no i))) (x : ∀ i, Fin (ng i) → ℤ × ℕ),
      (∀ i, actual39_unpack (c i) = charts i) ∧
      (∀ i, actual39_unpack (g i) = operations i) ∧
      ∀ i j, 0 < (x i j).2 ∧ ((x i j).1 : ℚ) / ((x i j).2 : ℚ) = points i j := by
  exact ⟨fun i => actual39_pack (charts i), fun i => actual39_pack (operations i),
    fun i j => ((points i j).num, (points i j).den), fun i => actual39_unpack_pack _,
    fun i => actual39_unpack_pack _, fun i j => ⟨(points i j).den_pos, Rat.num_div_den _⟩⟩

theorem actual39_unpack_jacobian {n m r : ℕ}
    (eqns : Fin r → MvPolynomial (Fin n × Fin m) ℚ)
    (origin : Fin n × Fin m → ℚ) :
    actual39_jacobian (fun i => actual39_unpack (actual39_pack (eqns i))) origin =
      actual39_jacobian eqns origin := by
  simp only [actual39_unpack_pack]
end
end Q484.Main
