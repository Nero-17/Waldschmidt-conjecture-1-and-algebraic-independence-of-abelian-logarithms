import JMCMAux
import JMCMZero

namespace Q484.JointCrystal

theorem cm_section_from_regular_charts (n : ℕ) (hn : 2 ≤ n)
    {G B : Type*} [AddCommGroup G] [AddCommGroup B]
    (label : localTorsion n B ≃ (ZMod n × ZMod n))
    (π : G →+ B) (lift : localTorsion n B → G)
    (proj : ∀ b, b ≠ 0 → π (lift b) = b.val)
    (regular : ∀ b c, b ≠ 0 → c ≠ 0 → b + c ≠ 0 → lift (b + c) = lift b + lift c) :
    ∃ s : localTorsion n B →+ G, (∀ b, π (s b) = b.val) ∧
      ∀ b, b ≠ 0 → s b = lift b := by
  obtain ⟨f, zero, agree, right, add⟩ :=
    normalize_local_torsion_lift n π lift proj regular
  have allAdd := cm_add_of_square_labels n hn label f zero
    (fun b c _ _ h => add b c h)
  exact ⟨{ toFun := f, map_zero' := zero, map_add' := allAdd }, right, agree⟩

end Q484.JointCrystal
