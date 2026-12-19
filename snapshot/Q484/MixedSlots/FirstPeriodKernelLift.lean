import Q484.Crystal.ExceptionNeroFirstIsogeny
import Q484.Height.VectorTorsion

namespace Q484.MixedSlots
open Q484.Crystal.NeroFirstCopy Q484.Height

theorem firstPeriodKernelLift {E D : Type} [AddCommGroup E] [AddCommGroup D]
    {F T : Fin 4 → Type} [∀ j, AddCommGroup (F j)] [∀ j, AddCommGroup (T j)]
    (e : killedBy 4900 E ≃+ killedBy 4900 D)
    (q : ∀ j, E →+ F j) (φ : ∀ j, D →+ T j)
    (degree : ∀ j, Nat.card (φ j).ker = firstDenominator j ^ 2)
    (lift : ∀ j x, q j x = 0 ↔ ∃ h : 4900 • x = 0, φ j (e ⟨x,h⟩).val = 0) :
    ∀ j, Nat.card (q j).ker = firstDenominator j ^ 2 := by
  intro j
  have dvd : firstDenominator j ^ 2 ∣ 4900 := by
    fin_cases j <;> decide
  have pos : 0 < Nat.card (φ j).ker := by
    rw [degree]
    fin_cases j <;> decide
  letI : Finite (φ j).ker := Nat.finite_of_card_ne_zero pos.ne'
  have kill (y : (φ j).ker) : 4900 • y.val = 0 := by
    rw [← degree j] at dvd
    obtain ⟨k,hk⟩ := dvd
    have hy : Nat.card (φ j).ker • y = 0 := card_nsmul_eq_zero'
    have hv : Nat.card (φ j).ker • y.val = 0 := congrArg Subtype.val hy
    rw [hk,mul_comm,mul_smul,hv,smul_zero]
  let f : (φ j).ker → (q j).ker := fun y =>
    ⟨(e.symm ⟨y.val,kill y⟩).val, (lift j _).mpr
      ⟨(e.symm ⟨y.val,kill y⟩).property,by
        change φ j (e (e.symm ⟨y.val,kill y⟩)).val = 0
        rw [e.apply_symm_apply]
        exact y.property⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      have he : e.symm ⟨x.val,kill x⟩ = e.symm ⟨y.val,kill y⟩ :=
        Subtype.ext (congrArg (fun z : (q j).ker => z.val) h)
      exact Subtype.ext (congrArg (fun z : killedBy 4900 D => z.val) (e.symm.injective he))
    · intro x
      obtain ⟨hx,hφ⟩ := (lift j x.val).mp x.property
      refine ⟨⟨(e ⟨x.val,hx⟩).val,hφ⟩,Subtype.ext ?_⟩
      exact congrArg (fun z : killedBy 4900 E => z.val) (e.symm_apply_apply ⟨x.val,hx⟩)
  exact (Nat.card_congr (Equiv.ofBijective f bij)).symm.trans (degree j)

#print axioms firstPeriodKernelLift
end Q484.MixedSlots
