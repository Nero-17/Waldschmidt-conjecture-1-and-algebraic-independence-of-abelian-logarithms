import Q484.MixedSlots.FirstPeriodKernelInput
namespace Q484.MixedSlots
open Q484.Height Q484.Crystal.NeroFirstCopy

theorem firstPeriodKernelMarked {E F D : Type} [AddCommGroup E] [AddCommGroup F]
    [AddCommGroup D] (a : Fin 4) (q : E →+ F) (dual : F →+ E)
    (res : E →+ D) (dst : F →+ D) (β : D →+ D)
    (comp : ∀ x, dual (q x) = (firstDenominator a ^ 2) • x)
    (mark : ∀ x, dst (q x) = β (res x))
    (good : ∃ e : killedBy 4900 F ≃+ killedBy 4900 D, ∀ y, (e y).val = dst y.val) :
    ∀ x, x ∈ q.ker ↔ 4900 • x = 0 ∧ β (res x) = 0 := by
  obtain ⟨e, he⟩ := good
  intro x
  change q x = 0 ↔ _
  constructor
  · intro hx
    have hd : firstDenominator a ^ 2 ∣ 4900 := by fin_cases a <;> decide
    obtain ⟨m, hm⟩ := hd
    refine ⟨?_, by rw [← mark, hx, map_zero]⟩
    rw [hm, Nat.mul_comm, mul_smul, ← comp, hx, map_zero, smul_zero]
  · rintro ⟨hx,hβ⟩
    have hy : 4900 • q x = 0 := by rw [← map_nsmul, hx, map_zero]
    have h : (⟨q x,hy⟩ : killedBy 4900 F) = 0 := by
      apply e.injective
      rw [map_zero]
      apply Subtype.ext
      rw [he]
      exact (mark x).trans hβ
    exact congrArg Subtype.val h

#print axioms firstPeriodKernelMarked
end Q484.MixedSlots
