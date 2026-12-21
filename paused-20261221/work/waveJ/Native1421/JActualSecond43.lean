import JActual43
namespace Q484.Curve
open Module MvPolynomial
open scoped Classical

variable {k K σ ρ ι : Type*} [Field k] [CharZero k] [Field K] [Algebra k K]
    [Fintype ρ] [Fintype ι]

theorem secondActual43Exceptional {X : Type*} (M : Matrix ρ ι (MvPolynomial σ k))
    {t : σ → K} (ht : AlgebraicIndependent k t)
    (V : Submodule k (ρ → k))
    (fixedSpace : V = ⨅ y : σ → k,
      ⨅ (_ : finrank k (columnsAt M y) = finrank K (columnsAt M t)), columnsAt M y)
    (points : Set X) (support : Finset X) (c : X → ℕ → ρ → k) (multiplicity : X → ℕ)
    (constant : ∀ x ∈ points, c x 0 = 0)
    (outside : ∀ x ∉ support, multiplicity x = 0)
    (U F G : Submodule k (PowerSeries k))
    [FiniteDimensional k U] [FiniteDimensional k F] [FiniteDimensional k G]
    (small : finrank K (columnsAt M t) < Fintype.card ρ)
    (inc : U ≤ G) (mul : ∀ u ∈ U, ∀ f ∈ F, u*f ∈ G)
    (rr : finrank k F + finrank k G = (∑ x ∈ support, multiplicity x) + 1 + finrank k U)
    (pull : Module.Dual k ((ρ → k) ⧸ V) →ₗ[k] U) (inj : Function.Injective pull)
    (jet : X → U →ₗ[k] PowerSeries k)
    (deriv : ∀ x ∈ points, ∀ l n, PowerSeries.coeff n (jet x (pull l)) =
      l (V.mkQ (differentialCoeffs (c x) n)))
    (vanish : ∀ x ∈ points, ∀ i < multiplicity x, ∀ l,
      PowerSeries.coeff i (jet x (pull l)) = 0)
    (attain : ∀ x ∈ points, ∃ l, PowerSeries.coeff (multiplicity x) (jet x (pull l)) ≠ 0) :
    (2 * finrank k G ≤ 2 * (finrank k (ρ → k) - finrank k V)) →
    ∀ x ∈ points, ExactSeriesOrder (annihilatorIdeal (columnsAt M t)
        (fun n i => algebraMap k K (c x n i))) 1 := by
  intro hzero
  obtain ⟨bad,hcard,hgood⟩ := actual43Exceptional M ht V fixedSpace points support c
    multiplicity constant outside U F G small inc mul rr pull inj jet deriv vanish attain
  rw [Nat.sub_eq_zero_of_le hzero] at hcard
  have hempty := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
  intro x hx
  exact hgood x hx (by simp [hempty])

end Q484.Curve
