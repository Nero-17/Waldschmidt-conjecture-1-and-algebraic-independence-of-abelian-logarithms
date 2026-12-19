import Q484.Crystal.ExceptionEtale
import Q484.Crystal.ExceptionNeroFirstIsogeny

namespace Q484.MixedSlots
open Q484.Crystal Q484.CrystalFull Q484.Height Q484.Crystal.NeroFirstCopy

theorem firstPeriodVeluKernelEquiv {E D C : Type}
    [AddCommGroup E] [AddCommGroup D] [AddCommGroup C]
    (j : Fin 4) (r : E →+ D) (src : D ≃+ C) (β : C →+ C)
    (H : AddSubgroup E)
    (hH : ∀ x, x ∈ H ↔ 4900 • x = 0 ∧ β (src (r x)) = 0)
    (good : ∃ e : killedBy 4900 E ≃+ killedBy 4900 D, ∀ x, (e x).val = r x.val)
    (order : Nat.card β.ker = firstDenominator j ^ 2) :
    ∃ f : H ≃+ (β.comp src.toAddMonoidHom).ker, ∀ x, (f x).val = r x.val := by
  obtain ⟨e,he⟩ := good
  have dvd : Nat.card β.ker ∣ 4900 := by
    rw [order]
    fin_cases j <;> decide
  have kill (y : (β.comp src.toAddMonoidHom).ker) : 4900 • y.val = 0 := by
    let z : β.ker := ⟨src y.val,y.property⟩
    have hz : Nat.card β.ker • z = 0 := card_nsmul_eq_zero'
    have hv : Nat.card β.ker • src y.val = 0 :=
      congrArg (fun u : β.ker => u.val) hz
    apply src.injective
    rw [map_nsmul,map_zero]
    obtain ⟨m,hm⟩ := dvd
    rw [hm,mul_comm,mul_smul,hv,smul_zero]
  obtain ⟨L,hL,f,hf⟩ := exception_etale_points r e he (β.comp src.toAddMonoidHom) kill
  have eq : L = H := by
    ext x
    exact (hL x).trans (hH x).symm
  subst L
  exact ⟨f,hf⟩

#print axioms firstPeriodVeluKernelEquiv
end Q484.MixedSlots
