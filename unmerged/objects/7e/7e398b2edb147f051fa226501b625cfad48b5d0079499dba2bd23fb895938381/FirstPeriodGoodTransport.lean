import Q484.MixedSlots.FirstPeriodResidueGood
import Q484.MixedSlots.FirstPeriodKernelMarked
namespace Q484.MixedSlots
open Q484.Crystal Q484.CrystalFull Q484.Height IsLocalRing

theorem firstPeriodGoodTransport {A C E D : Type}
    [AddCommGroup A] [AddCommGroup C] [AddCommGroup E] [AddCommGroup D]
    (a : A ≃+ E) (b : D ≃+ C) (s : E →+ D)
    (good : ∃ e : killedBy 4900 E ≃+ killedBy 4900 D, ∀ x, (e x).val = s x.val) :
    ∃ e : killedBy 4900 A ≃+ killedBy 4900 C, ∀ x, (e x).val = b (s (a x.val)) := by
  have restrict {P Q : Type} [AddCommGroup P] [AddCommGroup Q] (f : P ≃+ Q) :
      ∃ g : killedBy 4900 P ≃+ killedBy 4900 Q, ∀ x, (g x).val = f x.val := by
    refine ⟨{ toFun := fun x => ⟨f x.val, ?_⟩
              invFun := fun y => ⟨f.symm y.val, ?_⟩
              left_inv := fun x => Subtype.ext (f.symm_apply_apply x.val)
              right_inv := fun y => Subtype.ext (f.apply_symm_apply y.val)
              map_add' := fun x y => Subtype.ext (map_add f x.val y.val) },fun _ => rfl⟩
    · change 4900 • f x.val = 0
      rw [← map_nsmul,show 4900 • x.val = 0 from x.property,map_zero]
    · change 4900 • f.symm y.val = 0
      rw [← map_nsmul,show 4900 • y.val = 0 from y.property,map_zero]
  obtain ⟨u,hu⟩ := restrict a
  obtain ⟨v,hv⟩ := restrict b
  obtain ⟨e,he⟩ := good
  refine ⟨(u.trans e).trans v,fun x => ?_⟩
  change (v (e (u x))).val = _
  rw [hv,he,hu]

#print axioms firstPeriodGoodTransport
end Q484.MixedSlots
