import Q484.HeightFull.SigmaFrame
namespace Q484.Height
noncomputable section

def sigmaMultiply (S : ℂ → ℂ) (z v w : ℂ) :=
  sigmaInverse S z w * sigmaInverse S v w / sigmaInverse S (z+v) w

namespace SigmaPeriods
variable {S : ℂ → ℂ} {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)
include h

theorem mult_first (z v w : ℂ) (a : ℤ × ℤ) :
    sigmaMultiply S (z + Λ a) v w = sigmaMultiply S z v w := by
  rw [sigmaMultiply,sigmaMultiply,add_right_comm z (Λ a) v,h.left,h.left,
    mul_right_comm,mul_div_mul_right _ _ (Complex.exp_ne_zero _)]

theorem mult_last (z v w : ℂ) (a : ℤ × ℤ) :
    sigmaMultiply S z v (w + Λ a) = sigmaMultiply S z v w := by
  rw [sigmaMultiply,sigmaMultiply,h.right,h.right,h.right,mul_add,neg_add,Complex.exp_add,
    mul_mul_mul_comm,mul_div_mul_right _ _ (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))]

theorem mult_replace {C : Type} [AddCommGroup C] (u : ℂ →+ C)
    (exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z) {z v w z' v' w' : ℂ}
    (hz : u z = u z') (hv : u v = u v') (hw : u w = u w') :
    sigmaMultiply S z v w = sigmaMultiply S z' v' w' := by
  have tr {x y : ℂ} (e : u x = u y) : ∃ a, x = y + Λ a := by
    obtain ⟨a,ha⟩ := (exactness (x-y)).mp (by rw [map_sub,e,sub_self])
    exact ⟨a,by rw [ha,add_sub_cancel]⟩
  obtain ⟨a,rfl⟩ := tr hz
  obtain ⟨b,rfl⟩ := tr hv
  obtain ⟨c,rfl⟩ := tr hw
  have symm (x y t) : sigmaMultiply S x y t = sigmaMultiply S y x t := by
    rw [sigmaMultiply,sigmaMultiply,add_comm x y,mul_comm]
  rw [h.mult_last,h.mult_first,symm z' _ _,h.mult_first,symm v' z' _]

theorem mult_assoc (z v t w : ℂ) :
    sigmaMultiply S z v w * sigmaMultiply S (z+v) t w =
      sigmaMultiply S v t w * sigmaMultiply S z (v+t) w := by
  have nz (x y : ℂ) : sigmaInverse S x y ≠ 0 :=
    div_ne_zero (mul_ne_zero (h.nz _) (h.nz _)) (h.nz _)
  unfold sigmaMultiply
  rw [add_assoc]
  field_simp [nz]

end SigmaPeriods
end
end Q484.Height
