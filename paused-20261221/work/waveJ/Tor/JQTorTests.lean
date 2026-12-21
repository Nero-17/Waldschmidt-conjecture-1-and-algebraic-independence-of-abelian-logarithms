import Mathlib
namespace Q484.Local
theorem fw_incidence_test_card (n g draws : ℕ) :
    Fintype.card (Fin (n + 1) × (Fin (g + 1) ↪ Fin draws)) ≤
      (n + 1) * draws ^ (g + 1) := by
  classical
  have h : Fintype.card (Fin (g + 1) ↪ Fin draws) ≤
      Fintype.card (Fin (g + 1) → Fin draws) := by
    apply Fintype.card_le_of_injective
      (fun e : Fin (g + 1) ↪ Fin draws => e.toFun)
    intro e e' he
    exact Function.Embedding.ext (fun i => congrFun he i)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ h
theorem fw_incidence_test_empty_of_lt (n g draws : ℕ)
    (h : draws < g + 1) :
    IsEmpty (Fin (n + 1) × (Fin (g + 1) ↪ Fin draws)) := by
  refine ⟨fun t => ?_⟩
  have hc := Fintype.card_le_of_injective t.2 t.2.injective
  rw [Fintype.card_fin, Fintype.card_fin] at hc
  exact (Nat.not_le_of_lt h) hc
theorem fw_budget_actual {T : Type} [Fintype T] (bad c : T → ℕ)
    {S D C N g n draws : ℕ} (hs : 0 < S) (hg : 1 ≤ g)
    (ht : Fintype.card T ≤ (n+1) * draws^(g+1)) (hc : ∀ t, c t ≤ C)
    (hb : ∀ t, bad t * N^2 ≤ c t * S) (hd : D * N^(2*g) ≤ draws^2 * S)
    (h : (n+1) * draws^(g+1) * C + draws^2 < N^2) :
    (∑ t, bad t) + D < S := by
  have hn : 0 < N := by
    by_contra! hz
    have he : N = 0 := by omega
    simp [he] at h
  have hD : D * N^2 ≤ draws^2 * S :=
    (Nat.mul_le_mul_left D (Nat.pow_le_pow_right hn (show 2 ≤ 2*g by omega))).trans hd
  have hB : (∑ t, bad t) * N^2 ≤ (n+1) * draws^(g+1) * C * S := by
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ _t : T, C * S := Finset.sum_le_sum fun t _ => (hb t).trans (Nat.mul_le_mul_right _ (hc t))
      _ = Fintype.card T * C * S := by simp [mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)
  have hh := Nat.add_le_add hB hD
  rw [← add_mul, ← add_mul] at hh
  exact Nat.lt_of_mul_lt_mul_right (hh.trans_lt ((Nat.mul_lt_mul_of_pos_right h hs).trans_eq (Nat.mul_comm _ _)))
end Q484.Local
