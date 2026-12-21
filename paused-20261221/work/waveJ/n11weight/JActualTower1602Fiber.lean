import Q484.Curve.Hits
namespace Q484.Curve
open Module
variable {ι K : Type*} [Fintype ι] [Field K]

theorem tower1602Fiber (r a : ι → ℕ)
    (S : ∀ i, Submodule K (Fin (r i) → K)) :
    finrank K (∀ i, Fin (a i - r i) → ((Fin (r i) → K) ⧸ S i)) =
      ∑ i, (r i - finrank K (S i)) * (a i - r i) := by
  classical
  rw [Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hdim := (S i).finrank_quotient_add_finrank
  rw [Module.finrank_pi, Fintype.card_fin] at hdim
  have hquot : finrank K ((Fin (r i) → K) ⧸ S i) =
      r i - finrank K (S i) := by omega
  rw [Module.finrank_pi_fintype]
  simp [hquot, Nat.mul_comm]

theorem tower1602Incidence (r a : ι → ℕ)
    (S : ∀ i, Submodule K (Fin (r i) → K))
    {Y : Type*} [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    (chart : Y →ₗ[K] (K × (∀ i, Fin (a i - r i) → ((Fin (r i) → K) ⧸ S i))))
    (hc : Function.Injective chart)
    (projection : Y →ₗ[K] (∀ i, Fin (a i - r i) → Fin (r i) → K))
    (hp : Function.Surjective projection) :
    (∑ i, finrank K (S i) * (a i - r i)) ≤ 1 := by
  classical
  refine hits_incidence_bound r a (fun i => finrank K (S i)) (finrank K Y) ?_ ?_ ?_
  · intro i
    simpa using (S i).finrank_le
  · have h := LinearMap.finrank_le_finrank_of_surjective hp
    rw [Module.finrank_pi_fintype] at h
    simpa [Module.finrank_pi_fintype, Nat.mul_comm] using h
  · have h := LinearMap.finrank_le_finrank_of_injective hc
    rw [Module.finrank_prod, Module.finrank_self, tower1602Fiber, Nat.add_comm] at h
    exact h

#print axioms tower1602Incidence
end Q484.Curve
