import Q484.OneEquation.MarkedArithmeticLifts
import Q484.Division.Bounds
namespace Q484.OneEquation
open Q484.Division

theorem layer_finrank_bound {F : Type} [Field F] [NumberField F]
    {T : Type} [Fintype T] {n k m : ℕ}
    (hm : 0 < m)
    (h : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤
      (m:ℝ)^((k+1)*(Fintype.card (Fin n)^2 + Fintype.card (Fin n) + 1 + Fintype.card T + 1)+1)) :
    Module.finrank ℚ F ≤ (m^(k+1))^(n^2+n+Fintype.card T+3) := by
  have hd := (le_add_of_nonneg_right (rootDiscr_nonneg F)).trans h
  rw [Fintype.card_fin] at hd
  have hnat : Module.finrank ℚ F ≤ m^((k+1)*(n^2+n+1+Fintype.card T+1)+1) := by
    exact_mod_cast hd
  rw [← pow_mul]
  refine hnat.trans (Nat.pow_le_pow_right hm ?_)
  have hb : n^2+n+Fintype.card T+3 = (n^2+n+1+Fintype.card T+1)+1 := by omega
  rw [hb, Nat.mul_add (k+1) (n^2+n+1+Fintype.card T+1) 1, Nat.mul_one]
  exact Nat.add_le_add_left (Nat.succ_pos k) _

#print axioms layer_finrank_bound
end Q484.OneEquation
