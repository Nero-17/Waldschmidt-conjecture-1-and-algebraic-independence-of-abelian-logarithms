import Q484.Main.Corpet
open Filter Q484.Geometry
namespace Q484.Main
variable (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L]
  [CharZero L] [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
  (δ : ℝ) (hd : 0 < δ)
theorem reduction_generators_iff_span
    (S : Set (valuationSubring p L)) :
    (∀ a ∈ S, (Ideal.Quotient.mk   (Q484.Local.reductionIdeal (valuationSubring p L)     (fun b => b.2) (local_norm p L).2.1 δ hd)) a = 0) ↔ ∀ a ∈ Ideal.span S, (Ideal.Quotient.mk   (Q484.Local.reductionIdeal (valuationSubring p L)     (fun b => b.2) (local_norm p L).2.1 δ hd)) a = 0 := by
  constructor
  · intro h
    have hs : Ideal.span S ≤ RingHom.ker (Ideal.Quotient.mk   (Q484.Local.reductionIdeal (valuationSubring p L)     (fun b => b.2) (local_norm p L).2.1 δ hd)) := by
      apply Ideal.span_le.mpr
      intro a ha
      exact RingHom.mem_ker.mpr (h a ha)
    intro a ha
    exact RingHom.mem_ker.mp (hs ha)
  · intro h a ha
    exact h a (Ideal.subset_span ha)

theorem reduction_eventually_generators_iff_span
    {ι : Type} [Fintype ι] (a : ℕ → ι → valuationSubring p L) :
    (∀ i, ∀ᶠ n in atTop, (Ideal.Quotient.mk   (Q484.Local.reductionIdeal (valuationSubring p L)     (fun b => b.2) (local_norm p L).2.1 δ hd)) (a n i) = 0) ↔
      ∀ᶠ n in atTop, ∀ b ∈ Ideal.span (Set.range (a n)), (Ideal.Quotient.mk   (Q484.Local.reductionIdeal (valuationSubring p L)     (fun b => b.2) (local_norm p L).2.1 δ hd)) b = 0 := by
  constructor
  · intro h
    have hall : ∀ᶠ n in atTop, ∀ i, (Ideal.Quotient.mk   (Q484.Local.reductionIdeal (valuationSubring p L)     (fun b => b.2) (local_norm p L).2.1 δ hd)) (a n i) = 0 := Filter.eventually_all.mpr h
    filter_upwards [hall] with n hn
    apply (reduction_generators_iff_span p L δ hd (Set.range (a n))).mp
    rintro b ⟨i, rfl⟩
    exact hn i
  · intro h i
    filter_upwards [h] with n hn
    exact hn (a n i) (Ideal.subset_span (Set.mem_range_self i))
end Q484.Main
