import Q484.Curve.AllCommonOrders
namespace Q484.Curve
open Module MvPolynomial
open scoped Classical

variable {k K σ ρ ι : Type*} [Field k] [CharZero k] [Field K] [Algebra k K]
    [Fintype ρ] [Fintype ι]

theorem third43Excess {X : Type*} (M : Matrix ρ ι (MvPolynomial σ k))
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
    (∀ x ∈ points, ExactSeriesOrder (annihilatorIdeal (columnsAt M t)
      (fun n i => algebraMap k K (c x n i))) (multiplicity x + 1)) ∧
    (∑' x : points, multiplicity x.val) ≤ 2 * finrank k G - 2 * (finrank k (ρ → k) - finrank k V) ∧
    ∀ s : Finset X, (∀ x ∈ s, x ∈ points) →
      (∑ x ∈ s, multiplicity x) ≤ 2 * finrank k G - 2 * (finrank k (ρ → k) - finrank k V) := by
  classical
  obtain ⟨each, _, total, bound, _⟩ :=
    all_common_orders M ht V fixedSpace points support c multiplicity
      constant outside U F G small inc mul rr pull inj jet deriv vanish attain
  refine ⟨each, by simpa only [Nat.add_sub_cancel] using bound, ?_⟩
  intro s hs
  rw [total] at bound
  simp only [Nat.add_sub_cancel] at bound
  calc
    (∑ x ∈ s, multiplicity x) = ∑ x ∈ s.filter (· ∈ support), multiplicity x := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hx hnot
      exact outside x (fun h => hnot (Finset.mem_filter.mpr ⟨hx,h⟩))
    _ ≤ ∑ x ∈ support.filter (· ∈ points), multiplicity x := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx
        obtain ⟨hxs,hxsupp⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hxsupp,hs x hxs⟩
      · intro x _ _
        exact Nat.zero_le _
    _ ≤ _ := bound

end Q484.Curve
