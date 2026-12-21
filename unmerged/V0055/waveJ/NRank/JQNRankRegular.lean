import JQNRankBasis
namespace Q484.PositiveSection
theorem regularBasisOfAffineSpan {E : Type} [Field E] (K : Type) [Field K] [Algebra K E] [FiniteDimensional K E] (A : Subring E) (hspan : Submodule.span K (A : Set E) = ⊤) : ∃ b : Module.Basis (Fin (Module.finrank K E)) K E, ∀ i, b i ∈ A := by
  classical
  obtain ⟨t,ht,hi,hs⟩ := exists_linearIndependent K (A : Set E)
  have htop : ⊤ ≤ Submodule.span K (Set.range (fun x : t => (x : E))) := by
    rw [Subtype.range_coe, hi, hspan]
  let b : Module.Basis t K E := Module.Basis.mk hs htop
  letI : Finite t := Module.Finite.finite_basis b
  letI : Fintype t := Fintype.ofFinite t
  let e : t ≃ Fin (Module.finrank K E) := (Fintype.equivFin t).trans (finCongr (Module.finrank_eq_card_basis b).symm)
  refine ⟨b.reindex e, ?_⟩
  intro i
  rw [Module.Basis.reindex_apply]
  simpa [b] using ht (e.symm i).property
end Q484.PositiveSection

