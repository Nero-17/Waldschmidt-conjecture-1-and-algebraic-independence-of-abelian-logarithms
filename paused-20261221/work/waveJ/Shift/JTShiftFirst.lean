import JQShiftFirst

namespace Q484.Local
open Finset
open scoped Classical

/- Line 920. A fixed receiving test is evaluated on the translated
marked coordinate. Its finite bad set may include points off the coset.
The geometric estimate on its size remains a separate obligation. -/
set_option maxHeartbeats 750000 in
theorem fw_marked_translate_heavy {V G : Type} [AddCommGroup V] [AddCommGroup G]
    (F : Type*) [Field F] [CharZero F] (p : V →+ G) (onto : Function.Surjective p)
    [Module F p.ker] (n N : ℕ) (hn : 0 < N) (y b : V) (hb : N • b = y)
    [Fintype {z : V // N • z = y}] [Fintype {t : V // N • t = 0}]
    [Fintype {t : G // N • t = 0}]
    (L c : ℕ) (a : G) (bad : Finset G) :
    let Row := {z : V // N • z = y} × (Fin n → {t : V // N • t = 0})
    (univ.filter (fun x : Fin L → Row =>
      c ≤ (univ.filter (fun j => a + p (x j).1.val ∈ bad)).card)).card *
      Fintype.card {t : G // N • t = 0} ^ c ≤
      L.choose c * bad.card ^ c * Fintype.card (Fin L → Row) := by
  intro Row
  let B := univ.filter (fun t : {t : G // N • t = 0} => a + (t.val + p b) ∈ bad)
  have hB : B.card ≤ bad.card := by
    apply Finset.card_le_card_of_injOn (fun t => a + (t.val + p b))
    · exact fun _ ht => (mem_filter.mp ht).2
    · intro t _ u _ h
      exact Subtype.ext (add_right_cancel (add_left_cancel h))
  have he (r : Row) : (∃ t ∈ B, t.val = p r.1.val - p b) ↔ a + p r.1.val ∈ bad := by
    constructor
    · rintro ⟨t, ht, h⟩
      simpa only [h, sub_add_cancel] using (mem_filter.mp ht).2
    · intro h
      have ht : N • (p r.1.val - p b) = 0 := by
        rw [smul_sub, ← map_nsmul, ← map_nsmul, r.1.property, hb, sub_self]
      exact ⟨⟨_, ht⟩, mem_filter.mpr ⟨mem_univ _, by simpa only [sub_add_cancel] using h⟩, rfl⟩
  have h := (fw_row_factor_heavy F p onto n N hn y b hb L c B).1
  simp only [he] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB c)))

end Q484.Local
#print axioms Q484.Local.fw_marked_translate_heavy
