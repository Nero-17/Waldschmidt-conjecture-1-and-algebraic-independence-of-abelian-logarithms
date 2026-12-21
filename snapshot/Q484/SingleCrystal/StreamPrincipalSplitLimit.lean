import Q484.SingleCrystal.StreamWideLimit
namespace Q484.SingleCrystal
open Q484.Scales Filter

theorem streamPrincipalSplitLimit {m D : ℕ → ℕ} (h : PaperScale m D)
    {k bound : ℕ} (hk : 0 < k) (hb : 11 ≤ bound) (p : ℕ) (α c : ℝ) :
    ∀ᶠ i in atTop, ∀ t : ℕ, (t:ℝ) ≤ precision α (m i) (D i)*smoothR (m i)^c →
      t ≤ (m i)^10 ∧ (m i)^10*(2*p+15)+1 ≤ (m i)^bound ∧
      (m i)^10*(2*p+15) ≤ 2^(auxU k (m i)) := by
  filter_upwards [streamWideLimit h hk (by decide : 2 ≤ 10) p c α,
    h.m_top.eventually (eventually_gt_atTop (2*p+15)), h.m_top.eventually (grid_size hk 11)]
    with i small large grid
  intro t ht
  have hm : 0 < m i := lt_of_le_of_lt (Nat.zero_le _) large
  have hprod : (m i)^10*(2*p+15) < (m i)^11 := by
    rw [pow_succ (m i) 10]
    exact Nat.mul_lt_mul_of_pos_left large (pow_pos hm _)
  exact ⟨(Nat.le_mul_of_pos_right t (by omega : 0 < 2*p+15)).trans
    ((Nat.le_succ _).trans (small t ht).1),
    (Nat.succ_le_of_lt hprod).trans (Nat.pow_le_pow_right hm hb),hprod.le.trans grid⟩
#print axioms streamPrincipalSplitLimit
end Q484.SingleCrystal
