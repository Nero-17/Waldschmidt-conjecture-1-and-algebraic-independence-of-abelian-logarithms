import Q484.MixedSlots.ThreeShiftFixed

namespace Q484.CrystalFull
open Q484.Height Q484.MixedSlots

theorem deuring72_three_dual {E : Type*} [AddCommGroup E]
    {F : Fin 3 → Type*} [∀ i, AddCommGroup (F i)]
    (L : Fin 3 → AddSubgroup E)
    (card : ∀ i, Nat.card (L i) = ((![1,5,14] : Fin 3 → ℕ) i)^2)
    (v : ∀ i, E ⧸ L i ≃+ F i) :
    let q := fun i => (v i).toAddMonoidHom.comp (QuotientAddGroup.mk' (L i))
    (∀ i, Function.Surjective (q i)) ∧ ∃ q' : ∀ i, F i →+ E,
      ∀ i x, q' i (q i x) = ((![1,5,14] : Fin 3 → ℕ) i)^2 • x := by
  intro q
  have hk (i : Fin 3) : L i ≤ (nsmulAddMonoidHom (α := E) (((![1,5,14] : Fin 3 → ℕ) i)^2)).ker := by
    intro x hx
    have h := congrArg (L i).subtype
      (show Nat.card (L i) • (⟨x,hx⟩ : L i) = 0 from card_nsmul_eq_zero')
    rw [map_nsmul,map_zero,card] at h
    exact h
  let t := fun i => QuotientAddGroup.lift (L i)
    (nsmulAddMonoidHom (α := E) (((![1,5,14] : Fin 3 → ℕ) i)^2)) (hk i)
  refine ⟨fun i => (v i).surjective.comp (QuotientAddGroup.mk'_surjective (L i)),
    fun i => (t i).comp (v i).symm.toAddMonoidHom,?_⟩
  intro i x
  change t i ((v i).symm (v i (QuotientAddGroup.mk x))) = _
  rw [AddEquiv.symm_apply_apply]
  rfl

theorem deuring72_three_fixed {Γ E : Type*} [Group Γ] [AddCommGroup E] [DistribMulAction Γ E]
    {F : Fin 3 → Type*} [∀ i, AddCommGroup (F i)] [∀ i, DistribMulAction Γ (F i)]
    (L : Fin 3 → AddSubgroup E)
    (card : ∀ i, Nat.card (L i) = ((![1,5,14] : Fin 3 → ℕ) i)^2)
    (v : ∀ i, E ⧸ L i ≃+ F i) (N : ℕ) (g : Γ)
    (comm : ∀ i (x : E), v i (QuotientAddGroup.mk (g • x)) = g • v i (QuotientAddGroup.mk x))
    (fixed : ∀ x : killedBy (25 * 196 * N) E, g • x.val = x.val) :
    ∀ i, ∀ y : killedBy N (F i), g • y.val = y.val := by
  obtain ⟨onto,t,ht⟩ := deuring72_three_dual L card v
  exact threeShiftFixedAll N (fun i => (v i).toAddMonoidHom.comp (QuotientAddGroup.mk' (L i)))
    t onto ht g comm fixed

#print axioms deuring72_three_fixed
end Q484.CrystalFull
