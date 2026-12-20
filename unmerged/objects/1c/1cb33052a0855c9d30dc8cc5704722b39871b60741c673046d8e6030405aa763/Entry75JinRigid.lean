import Q484.SingleCrystal.WindowRigidSection
import Q484.SingleCrystal.WindowWeil
namespace Q484.JointCrystal
open Q484.Height
set_option maxHeartbeats 1600000
noncomputable section
variable {A H L : Type} [AddCommGroup A] [AddCommGroup H] [Field L]
  (N : ℕ) (s : H →+ A) (κ : s.ker ≃+ Additive Lˣ)
  (u : A →+ H) (hu : ∀ x, s (u x) = N • x)

def entry75JinSplit : nPullback N s ≃+ (A × Additive Lˣ) where
  toFun x := (x.val.1, κ ⟨x.val.2 - u x.val.1, by
    change s (x.val.2 - u x.val.1) = 0
    rw [map_sub, hu, show N • x.val.1 = s x.val.2 from x.property, sub_self]⟩)
  invFun y := ⟨(y.1,(κ.symm y.2).val + u y.1), by
    change N • y.1 = s ((κ.symm y.2).val + u y.1)
    rw [map_add,hu,show s (κ.symm y.2).val = 0 from (κ.symm y.2).property,zero_add]⟩
  left_inv := by
    intro x
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · simp
  right_inv := by
    intro y
    apply Prod.ext
    · rfl
    · dsimp
      apply κ.symm.injective
      rw [κ.symm_apply_apply]
      apply Subtype.ext
      exact add_sub_cancel_right _ _
  map_add' := by
    intro x y
    apply Prod.ext
    · rfl
    · dsimp
      rw [← map_add]
      apply congrArg κ
      apply Subtype.ext
      simp
      <;> abel

theorem entry75JinSplit_pair (g : A → Lˣ)
    (rigid : ∀ a : killedBy N A, (κ ⟨u a.val,by
      change s (u a.val) = 0
      rw [hu]; exact a.property⟩).toMul = g 0 / g a.val)
    (a : killedBy N A) :
    ((entry75JinSplit N s κ u hu (pullbackSection N s a).val).2).toMul = g a.val / g 0 := by
  let v : s.ker := ⟨u a.val,by change s (u a.val) = 0; rw [hu]; exact a.property⟩
  have hv : (entry75JinSplit N s κ u hu (pullbackSection N s a).val).2 = κ (-v) := by
    apply congrArg κ
    exact Subtype.ext (zero_sub (u a.val))
  rw [hv,map_neg]
  change (κ v).toMul⁻¹ = _
  rw [show (κ v).toMul = _ from rigid a, inv_div]

#print axioms entry75JinSplit_pair
end
end Q484.JointCrystal
