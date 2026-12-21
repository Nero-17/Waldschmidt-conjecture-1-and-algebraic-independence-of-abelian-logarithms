import JHeightQuadratic

namespace Q484.AddChange

private theorem actualDefectNonpos {G : Type*} [AddCommGroup G]
    (D : G → G → ℝ) (B : ℝ)
    (hd : ∀ x y, D (x + x) (y + y) = 4 * D x y)
    (hb : ∀ x y, D x y ≤ B) (x y : G) :
    D x y ≤ 0 := by
  by_contra! hp
  obtain ⟨n, hn⟩ := exists_nat_gt (B / D x y)
  have growth : ∀ k : ℕ, ∃ u v : G, ((k : ℝ) + 1) * D x y ≤ D u v := by
    intro k
    induction k with
    | zero => exact ⟨x, y, by simp⟩
    | succ k ih =>
      obtain ⟨u, v, huv⟩ := ih
      refine ⟨u + u, v + v, ?_⟩
      rw [hd, Nat.cast_succ]
      have hprod : 0 ≤ (k : ℝ) * D x y := mul_nonneg (Nat.cast_nonneg k) hp.le
      linarith only [huv, hprod, hp]
  obtain ⟨u, v, huv⟩ := growth n
  linarith only [huv, hb u v, (div_lt_iff₀ hp).mp hn, hp]

theorem actualHeightLaw {G : Type*} [AddCommGroup G]
    (H h : G → ℝ) (C B : ℝ)
    (hd : ∀ x, h (x + x) = 4 * h x)
    (bound : ∀ z, |H z - h z| ≤ C)
    (upper : ∀ x y, H (x + y) + H (x - y) ≤ 2 * H x + 2 * H y + B)
    (x y : G) :
    h (x + y) + h (x - y) = 2 * h x + 2 * h y := by
  have hle := actualDefectNonpos
    (fun u v => h (u + v) + h (u - v) - 2 * h u - 2 * h v) (B + 6 * C)
    (by
      intro u v
      rw [show u + u + (v + v) = (u + v) + (u + v) by abel,
          show u + u - (v + v) = (u - v) + (u - v) by abel,
          hd (u + v), hd (u - v), hd u, hd v]
      ring)
    (by
      intro u v
      linarith only [upper u v, (abs_le.mp (bound (u + v))).1,
        (abs_le.mp (bound (u - v))).1, (abs_le.mp (bound u)).2,
        (abs_le.mp (bound v)).2])
  have hrev := hle (x + y) (x - y)
  rw [show x + y + (x - y) = x + x by abel,
      show x + y - (x - y) = y + y by abel, hd x, hd y] at hrev
  linarith only [hle x y, hrev]

end Q484.AddChange
