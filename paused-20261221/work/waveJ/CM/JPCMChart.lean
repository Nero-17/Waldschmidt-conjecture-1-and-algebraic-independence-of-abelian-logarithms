import JMCMProduct
namespace Q484.JointCrystal

theorem cm_chart_action {I F G B : Type*} [Field F] [AddCommGroup G] [AddCommGroup B]
    (π : G →+ B) (ι : (I → Additive Fˣ) →+ G)
    (chart : B → (I → Fˣ) → G)
    (proj : ∀ b, b ≠ 0 → ∀ t, π (chart b t) = b)
    (exactness : ∀ g, π g = 0 ↔ ∃ k, ι k = g)
    (shift : ∀ b, b ≠ 0 → ∀ k t,
      ι k + chart b t = chart b (fun i => (k i).toMul * t i))
    (c : G → I → Fˣ) (read : ∀ b, b ≠ 0 → ∀ t, c (chart b t) = t)
    (k : I → Additive Fˣ) (g : G) (i : I) (hg : π g ≠ 0) :
    c (ι k + g) i = (k i).toMul * c g i := by
  obtain ⟨a, ha⟩ := (exactness (g - chart (π g) 1)).mp
    (by rw [map_sub, proj _ hg, sub_self])
  have ht := (shift _ hg a 1).symm.trans
    (show ι a + chart (π g) 1 = g by rw [ha, sub_add_cancel])
  rw [← ht, shift _ hg, read _ hg, read _ hg]

end Q484.JointCrystal
