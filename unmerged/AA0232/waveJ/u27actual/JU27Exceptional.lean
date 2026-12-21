import Mathlib

namespace Q484.U27Actual

def exceptional (H B : ℕ) : Finset ℤ :=
  ((H + 1).divisors ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ)).image
    (fun p : ℕ × ℤ => (p.1 : ℤ) * p.2)

theorem mem_exceptional {H B a : ℕ} {v : ℤ}
    (ha : a ∣ H + 1) (hv : |v| ≤ (B : ℤ)) :
    (a : ℤ) * v ∈ exceptional H B := by
  exact Finset.mem_image.mpr ⟨(a, v), Finset.mem_product.mpr
    ⟨Nat.mem_divisors.mpr ⟨ha, Nat.succ_ne_zero H⟩,
      Finset.mem_Icc.mpr (abs_le.mp hv)⟩, rfl⟩

theorem card_exceptional (H B : ℕ) :
    (exceptional H B).card ≤ (H + 1).divisors.card * (2 * B + 1) := by
  unfold exceptional
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Int.card_Icc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem outside_exceptional {H B : ℕ} {z : ℤ} (hz : z ∉ exceptional H B) :
    ∀ a : ℕ, a ∣ H + 1 → ∀ v : ℤ, z = (a : ℤ) * v → (B : ℤ) < |v| := by
  intro a ha v heq
  apply lt_of_not_ge
  intro hv
  exact hz (heq.symm ▸ mem_exceptional ha hv)

end Q484.U27Actual
