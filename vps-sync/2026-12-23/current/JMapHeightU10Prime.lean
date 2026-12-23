import Q484.Criterion.Prime
namespace Q484.OneEquation

theorem u10_common_prime {ι κ : Type*} (pool : Finset ℕ)
    (families : Finset κ) (bad : κ → Finset ℕ)
    (indices : Finset ι) (z : ι → ℂ) (ε : ℝ)
    (hp : ∀ q ∈ pool, Nat.Prime q)
    (hscale : ∀ q ∈ pool, ∀ r ∈ pool, q ≠ r → 2 * ε * q * r ≤ 1)
    (hcard : indices.card + (families.biUnion bad).card < pool.card) :
    ∃ q ∈ pool, Nat.Prime q ∧ (∀ i ∈ families, q ∉ bad i) ∧
      ∀ i ∈ indices, ∀ j : ℤ, ¬ (q : ℤ) ∣ j → ε ≤ ‖(j : ℂ) / q + z i‖ := by
  classical
  let good := pool \ families.biUnion bad
  have hsub : pool ⊆ good ∪ families.biUnion bad := by
    intro q hq
    by_cases h : q ∈ families.biUnion bad
    · exact Finset.mem_union.mpr (.inr h)
    · exact Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨hq,h⟩))
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hg : indices.card < good.card := by omega
  have incl : good ⊆ pool := fun _ h => (Finset.mem_sdiff.mp h).1
  obtain ⟨q,hq,havoid⟩ := Q484.Criterion.exists_avoiding_prime good indices z ε
    (fun r hr => hp r (incl hr))
    (fun r hr t ht => hscale r (incl hr) t (incl ht)) hg
  exact ⟨q,incl hq,hp q (incl hq),fun i hi h =>
    (Finset.mem_sdiff.mp hq).2 (Finset.mem_biUnion.mpr ⟨i,hi,h⟩),havoid⟩
end Q484.OneEquation
