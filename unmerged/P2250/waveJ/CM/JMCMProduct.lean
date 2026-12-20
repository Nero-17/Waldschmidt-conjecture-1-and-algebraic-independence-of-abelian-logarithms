import JMCMSection

namespace Q484.JointCrystal

theorem cm_section_from_torus_coordinates (n : ℕ) (hn : 2 ≤ n)
    {G B I F : Type*} [AddCommGroup G] [AddCommGroup B] [Field F]
    (label : localTorsion n B ≃ (ZMod n × ZMod n))
    (ι : (I → Additive Fˣ) →+ G) (π : G →+ B)
    (exactness : ∀ g : G, π g = 0 ↔ ∃ k, ι k = g)
    (c : G → I → Fˣ)
    (act : ∀ t g i, π g ≠ 0 → c (ι t + g) i = (t i).toMul * c g i)
    (lift : localTorsion n B → G)
    (proj : ∀ b, b ≠ 0 → π (lift b) = b.val)
    (products : ∀ b d, b ≠ 0 → d ≠ 0 → b + d ≠ 0 →
      ∀ i, c (lift (b+d)) i = c (lift b + lift d) i) :
    ∃ s : localTorsion n B →+ G, (∀ b, π (s b) = b.val) ∧
      ∀ b, b ≠ 0 → s b = lift b := by
  apply cm_section_from_regular_charts n hn label π lift proj
  intro b d hb hd h
  have hp : π (lift b + lift d) = (b+d).val := by
    rw [map_add, proj b hb, proj d hd] <;> rfl
  have hnz : π (lift b + lift d) ≠ 0 := by
    rw [hp]
    exact fun e => h (Subtype.ext e)
  obtain ⟨t, ht⟩ := (exactness (lift (b + d) - (lift b + lift d))).mp
    (by rw [map_sub, proj _ h, hp, sub_self])
  have ht0 : t = 0 := by
    funext i
    have e := act t (lift b + lift d) i hnz
    rw [ht, sub_add_cancel, products b d hb hd h i] at e
    have hi : (t i).toMul = 1 :=
      mul_right_cancel (e.symm.trans (one_mul _).symm)
    exact congrArg Additive.ofMul hi
  exact sub_eq_zero.mp (ht.symm.trans (by rw [ht0, map_zero]))

end Q484.JointCrystal
