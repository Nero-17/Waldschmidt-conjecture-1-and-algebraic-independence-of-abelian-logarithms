import Q484.Curve.AllCommonOrders
namespace Q484.Curve
open Module MvPolynomial
open scoped Classical

variable {k K σ ρ ι : Type*} [Field k] [CharZero k] [Field K] [Algebra k K]
    [Fintype ρ] [Fintype ι]

theorem actual43Exceptional {X : Type*} (M : Matrix ρ ι (MvPolynomial σ k))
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
    ∃ bad : Finset X,
      bad.card ≤ 2 * finrank k G - 2 * (finrank k (ρ → k) - finrank k V) ∧
      ∀ x ∈ points, x ∉ bad → ExactSeriesOrder (annihilatorIdeal (columnsAt M t)
        (fun n i => algebraMap k K (c x n i))) 1 := by
  obtain ⟨each,_,total,bound,_⟩ := all_common_orders M ht V fixedSpace points support c
    multiplicity constant outside U F G small inc mul rr pull inj jet deriv vanish attain
  let active := support.filter (· ∈ points)
  let bad := active.filter (fun x => multiplicity x ≠ 0)
  refine ⟨bad, ?_, ?_⟩
  · rw [total] at bound
    apply le_trans _ bound
    calc
      bad.card = ∑ _x ∈ bad, (1 : ℕ) := by simp
      _ ≤ ∑ x ∈ bad, ((multiplicity x + 1) - 1) := by
        apply Finset.sum_le_sum
        intro x hx
        have hn : multiplicity x ≠ 0 := (Finset.mem_filter.mp hx).2
        omega
      _ ≤ ∑ x ∈ active, ((multiplicity x + 1) - 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  · intro x hx hnot
    have hz : multiplicity x = 0 := by
      by_contra hn
      have hs : x ∈ support := by
        by_contra h
        exact hn (outside x h)
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hs,hx⟩,hn⟩)
    simpa [hz] using each x hx

end Q484.Curve
