import Q484.MixedSlots.FirstPeriodKernelResidue

namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots

theorem specialN7FixedKernel23 {E D U : Type} [AddCommGroup E] [AddCommGroup D]
    [AddCommGroup U] (r₀ : E →+ D) (sourceMark : D ≃+ U)
    (good : ∃ e : killedBy 4900 E ≃+ killedBy 4900 D, ∀ x, (e x).val = r₀ x.val)
    (β : Fin 4 → U →+ U)
    (order : ∀ j, Nat.card (β j).ker = firstDenominator j ^ 2) :
    ∃ L : Fin 4 → AddSubgroup E, ∀ j,
      (∀ x, x ∈ L j ↔ 4900 • x = 0 ∧ β j (sourceMark (r₀ x)) = 0) ∧
      (∃ f : L j ≃+ ((β j).comp sourceMark.toAddMonoidHom).ker,
        ∀ x, (f x).val = r₀ x.val) ∧
      ∀ (F : Type) [AddCommGroup F] (q : E →+ F), q.ker = L j →
        ∀ x, x ∈ q.ker ↔ 4900 • x = 0 ∧ β j (sourceMark (r₀ x)) = 0 := by
  obtain ⟨e,he⟩ := good
  have kill (j : Fin 4) (y : ((β j).comp sourceMark.toAddMonoidHom).ker) :
      4900 • y.val = 0 := by
    have dvd : Nat.card (β j).ker ∣ 4900 := by
      rw [order]
      fin_cases j <;> decide
    let z : (β j).ker := ⟨sourceMark y.val, y.property⟩
    have hz : Nat.card (β j).ker • z = 0 := card_nsmul_eq_zero'
    have hv : Nat.card (β j).ker • sourceMark y.val = 0 := congrArg Subtype.val hz
    obtain ⟨m,hm⟩ := dvd
    apply sourceMark.injective
    rw [map_nsmul, map_zero, hm, Nat.mul_comm, mul_smul, hv, smul_zero]
  choose L hL using fun j => exception_etale_points r₀ e he
    ((β j).comp sourceMark.toAddMonoidHom) (kill j)
  refine ⟨L, fun j => ⟨(hL j).1, (hL j).2, ?_⟩⟩
  intro F inst q hq x
  rw [hq]
  exact (hL j).1 x

#print axioms specialN7FixedKernel23
end Q484.Crystal.NeroFirstCopy
