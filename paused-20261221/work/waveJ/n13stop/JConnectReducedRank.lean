import JRealPrimeSpan
namespace Q484.N13
open Module

theorem prime_index_of_reduced_rank_loss {p : ℕ} [Fact p.Prime]
    {G V U : Type} [AddCommGroup G] [AddCommGroup V] [AddCommGroup U]
    [Module (ZMod p) V] [Module (ZMod p) U]
    [FiniteDimensional (ZMod p) V] [FiniteDimensional (ZMod p) U]
    (S B : AddSubgroup G) (g : G ≃+ G) (π : G →+ V) (hπ : Function.Surjective π)
    (A : U →ₗ[ZMod p] V) (hdim : finrank (ZMod p) U < finrank (ZMod p) V)
    (hS : ∀ x ∈ S, π x ∈ LinearMap.range A)
    (hB : ∀ x ∈ B, π (g.symm x) ∈ LinearMap.range A) :
    p ∣ (S ⊔ B.map g.symm.toAddMonoidHom).index := by
  apply prime_dvd_of_missing_reduction S B g π
  have hle : Submodule.span (ZMod p)
      (π '' (S : Set G) ∪ (π ∘ g.symm) '' (B : Set G)) ≤ LinearMap.range A := by
    apply Submodule.span_le.mpr
    intro y hy
    rcases hy with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩
    · exact hS x hx
    · exact hB x hx
  by_contra! hall
  have htop : LinearMap.range A = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨x,rfl⟩ := hπ y
    exact hle (hall x)
  have heq := A.finrank_range_add_finrank_ker
  rw [htop, finrank_top] at heq
  omega
end Q484.N13
