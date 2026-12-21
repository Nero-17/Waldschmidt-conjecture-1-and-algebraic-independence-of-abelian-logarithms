import Q484.General.DenseSelection

namespace Q484.MixedSlots
open Filter Q484.General Q484.Scales Q484.Main

theorem slotRowStage {ι : Type} [Fintype ι] [DecidableEq ι]
    {e : ι} {h : ι → ℂ} {G : Set (ι → ℤ)} {k p b d : ℕ}
    {j q : ℕ → ℕ} {P : ℕ → Finset ℕ} (hb : 0 < b)
    (sel : ∀ᶠ r in atTop, DenseSelectedAt e h G k p b d r (j r) (q r) (P r)) :
    ∀ᶠ r in atTop, prevBits b r (j r) ≤ stageSize d (level b d r) (j r) := by
  filter_upwards [sel, eventually_ge_atTop 1] with r hs hr
  have hstep : step b (j r) ≤ cap b d :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < 8*b)).trans (cap_gt hb hs.stage.le).le
  exact (Nat.div_le_self (r ^ step b (j r)) r).trans
    ((Nat.pow_le_pow_right hr hstep).trans
      ((Nat.lt_two_pow_self (n := r^cap b d)).le.trans
        (stageSize_ge d (level b d r) (j r) (by unfold level; exact one_le_pow₀ (by decide)))))

#print axioms slotRowStage
end Q484.MixedSlots
