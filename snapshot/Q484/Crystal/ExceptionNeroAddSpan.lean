import Mathlib

namespace Q484.Crystal

theorem exceptionNeroAddSpan {D H ι : Type*} [AddCommGroup D] [Module ℚ D]
    [AddCommGroup H] (f g : D →+ H)
    (hcancel : ∀ n : ℕ, n ≠ 0 → Function.Injective (fun x : H => n • x))
    (b : ι → D) (hb : ∀ i, f (b i) = g (b i))
    (x : D) (hx : x ∈ Submodule.span ℚ (Set.range b)) :
    f x = g x := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    exact hb i
  | zero => rw [map_zero,map_zero]
  | add y z _ _ hy hz => rw [map_add,map_add,hy,hz]
  | smul q y _ hy =>
    have clear : q.den • (q • y) = q.num • y := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_smul,
        mul_comm, Rat.mul_den_eq_num]
    apply hcancel q.den q.den_nz
    change q.den • f (q • y) = q.den • g (q • y)
    rw [← map_nsmul, ← map_nsmul, clear, map_zsmul, map_zsmul, hy]

#print axioms exceptionNeroAddSpan
end Q484.Crystal
