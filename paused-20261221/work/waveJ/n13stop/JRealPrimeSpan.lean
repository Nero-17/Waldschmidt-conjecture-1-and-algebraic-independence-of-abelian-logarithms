import JInputPrimeCharacter
namespace Q484.N13

theorem prime_dvd_of_missing_reduction {G V : Type} [AddCommGroup G]
    {p : ℕ} [Fact p.Prime] [AddCommGroup V] [Module (ZMod p) V]
    (S B : AddSubgroup G) (g : G ≃+ G) (π : G →+ V)
    (hout : ∃ x, π x ∉ Submodule.span (ZMod p)
      (π '' (S : Set G) ∪ (π ∘ g.symm) '' (B : Set G))) :
    p ∣ (S ⊔ B.map g.symm.toAddMonoidHom).index := by
  classical
  let W := Submodule.span (ZMod p) (π '' (S : Set G) ∪ (π ∘ g.symm) '' (B : Set G))
  obtain ⟨x,hx⟩ := hout
  have hzero (y : V) : W.mkQ y = 0 ↔ y ∈ W := by
    change y ∈ LinearMap.ker W.mkQ ↔ y ∈ W
    rw [Submodule.ker_mkQ]
  let b := Module.Free.chooseBasis (ZMod p) (V ⧸ W)
  obtain ⟨i, hi⟩ : ∃ i, b.repr (W.mkQ (π x)) i ≠ 0 := by
    by_contra! hall
    apply hx
    apply (hzero _).mp
    apply b.repr.injective
    rw [map_zero]
    ext i
    exact hall i
  let χ := (b.coord i).comp W.mkQ
  have vanish (y : V) (hy : y ∈ W) : χ y = 0 := by
    change b.coord i (W.mkQ y) = 0
    rw [(hzero y).mpr hy, map_zero]
  refine prime_index_of_nonzero_character S B g (χ.toAddMonoidHom.comp π) ⟨x,hi⟩ ?_ ?_
  · intro y hy
    exact vanish (π y) (Submodule.subset_span (Or.inl ⟨y,hy,rfl⟩))
  · intro y hy
    exact vanish (π (g.symm y)) (Submodule.subset_span (Or.inr ⟨y,hy,rfl⟩))

end Q484.N13
