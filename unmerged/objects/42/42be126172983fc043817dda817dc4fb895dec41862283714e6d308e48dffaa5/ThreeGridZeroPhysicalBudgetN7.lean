import Q484.MixedSlots.ThreeGridZeroOriginalRankN7
import Q484.MixedSlots.ThreeGridZeroPatchCountN7
import Q484.MixedSlots.ThreeGridDSlotN7
import Q484.Scales.Paper
namespace Q484.Crystal.NeroFirstCopy
open Q484.Smooth Q484.Scales Q484.Main Filter
open scoped Classical

theorem threeGridZeroPhysicalBudgetN7 {I J : Type} [Fintype I] [Fintype J]
    {d : ℕ} (e : Coord I J ≃ Fin d) {m deg : ℕ → ℕ} (scale : PaperScale m deg)
    {k : ℕ} (hk : 0 < k) :
    ∀ᶠ n in atTop, let N := m n ^ k
    let G := Multiplicative (Fin d → ZMod N)
    ∀ [NeZero N] (order : ℕ),
      let c := Fintype.card (Label I J) * Fintype.card G / N^2
      (Fintype.card (JetIndex d order) * c) * ⌊smoothR (m n)⌋₊^31 ≤
        1 * Fintype.card (JetIndex d order × G) := by
  have small := ((scale.R_D 31 (a:=1) zero_lt_one).trans
    (scale.D_m 1 (a:=1) zero_lt_one)).def (show (0:ℝ) < 1 by norm_num)
  filter_upwards [small,scale.m_top.eventually (eventually_ge_atTop (Fintype.card (Label I J)))]
    with n hsmall hcard
  intro N G inst order c
  have hx := smoothR_pos (m n)
  have hr : smoothR (m n) ^ (31:ℕ) ≤ (m n:ℝ) := by
    change ‖smoothR (m n) ^ (31:ℝ)‖ ≤ 1 * ‖(m n:ℝ)^(1:ℝ)‖ at hsmall
    rw [show (31:ℝ) = ((31:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.rpow_one,one_mul,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hx.le _),
      abs_of_nonneg (Nat.cast_nonneg _)] at hsmall
    exact hsmall
  have hf : ⌊smoothR (m n)⌋₊^31 ≤ m n := by
    exact_mod_cast (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hx.le) 31).trans hr
  have hn : m n ≤ N := Nat.le_self_pow hk.ne' _
  have size : Fintype.card (Label I J) * ⌊smoothR (m n)⌋₊^31 ≤ 1 * N^2 := by
    rw [one_mul,pow_two]
    exact Nat.mul_le_mul (hcard.trans hn) (hf.trans hn)
  exact threeGridZeroOriginalBudgetN7 (d:=d) (J:=order) (G:=G)
    (threeGridZeroPatchFeeN7 (G:=G) (I:=Label I J) (N:=N) size)

theorem threeGridZeroPhysicalCountN7 {I J V : Type} [Fintype I] [Fintype J]
    {d N : ℕ} [NeZero N] (e : Coord I J ≃ Fin d)
    (perm : V → Equiv.Perm (Multiplicative (Fin d → ZMod N)))
    (bad : V → Finset (Multiplicative (Fin d → ZMod N)))
    (hit : V → Label I J → ZMod N × ZMod N → Prop)
    (unique : ∀ v i p q, hit v i p → hit v i q → p = q)
    (cover : ∀ v x, x ∈ bad v → ∃ i,
      hit v i ((perm v x).toAdd (e (.inr (i,0))), (perm v x).toAdd (e (.inr (i,1))))) :
    ∀ v, (bad v).card ≤
      Fintype.card (Label I J) * Fintype.card (Multiplicative (Fin d → ZMod N)) / N^2 :=
  threeGridZeroPatchCountN7 (threeGridDSlotN7 e) perm bad hit unique cover
#print axioms threeGridZeroPhysicalBudgetN7
#print axioms threeGridZeroPhysicalCountN7
end Q484.Crystal.NeroFirstCopy

