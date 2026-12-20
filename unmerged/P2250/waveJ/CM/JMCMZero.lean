import JKSection

namespace Q484.JointCrystal

theorem normalize_local_torsion_lift (n : ℕ)
    {G B : Type*} [AddCommGroup G] [AddCommGroup B]
    (π : G →+ B) (lift : localTorsion n B → G)
    (proj : ∀ b, b ≠ 0 → π (lift b) = b.val)
    (add : ∀ b c, b ≠ 0 → c ≠ 0 → b + c ≠ 0 → lift (b + c) = lift b + lift c) :
    ∃ s : localTorsion n B → G, s 0 = 0 ∧ (∀ b, b ≠ 0 → s b = lift b) ∧
      (∀ b, π (s b) = b.val) ∧ (∀ b c, b + c ≠ 0 → s (b + c) = s b + s c) := by
  classical
  let s : localTorsion n B → G := fun b => if b = 0 then 0 else lift b
  have zero : s 0 = 0 := if_pos rfl
  have agree : ∀ b, b ≠ 0 → s b = lift b := fun _ hb => if_neg hb
  refine ⟨s, zero, agree, ?_, ?_⟩
  · intro b
    by_cases hb : b = 0
    · subst b
      rw [zero, map_zero] <;> rfl
    · rw [agree b hb, proj b hb]
  · intro b c h
    by_cases hb : b = 0
    · subst b
      rw [zero_add, zero, zero_add]
    by_cases hc : c = 0
    · subst c
      rw [add_zero, zero, add_zero]
    rw [agree _ h, agree b hb, agree c hc, add b c hb hc h]

end Q484.JointCrystal
