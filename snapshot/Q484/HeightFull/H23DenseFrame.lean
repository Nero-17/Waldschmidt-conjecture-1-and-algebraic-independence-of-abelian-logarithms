import Q484.HeightFull.H23CubeDense

namespace Q484.Height
open Filter

theorem h23DenseFrame {L T A : Type} [Field L] [Algebra L ℂ]
    [AddCommGroup T] [AddCommGroup A] [Infinite A]
    (i : Additive Lˣ →+ T) (p : T →+ A) (inj : Function.Injective i)
    (ker : ∀ y, p y = 0 ↔ ∃ m, i m = y)
    (s : A → T) (sec : ∀ x, p (s x) = x)
    (μ : A → A → Additive Lˣ) (unit : μ 0 0 = 0)
    (assoc : ∀ x y z, μ x y + μ (x+y) z = μ y z + μ x (y+z))
    (X : Set A) (dense : ∀ᶠ x in cofinite, x ∈ X)
    (good : ∀ x ∈ X, ∀ᶠ y in cofinite, i (μ x y) = s x + s y - s (x+y)) :
    ∃ t : A → T, (∀ x, p (t x) = x) ∧ (∀ x ∈ X, t x = s x) ∧ t 0 = 0 ∧
      (∀ x y, i (μ x y) = t x + t y - t (x+y)) ∧
      ∃ frame : T → ℂ, frame 0 = 1 ∧
        (∀ m y, frame (i m + y) = algebraMap L ℂ (m.toMul : L) * frame y) ∧
        (∀ x, frame (t x) = 1) ∧
        ∀ y z, frame (y + z) = frame y * frame z *
          algebraMap L ℂ ((μ (p y) (p z)).toMul : L) := by
  obtain ⟨t, ht, same, law⟩ := h23CubeDense i p
    (fun m => (ker _).mpr ⟨m, rfl⟩) s sec μ assoc X dense good
  have base : t 0 = 0 := by
    simpa only [unit, map_zero, zero_add, add_sub_cancel_right] using (law 0 0).symm
  obtain ⟨frame, origin, translate, normal⟩ := h23FrameCoord i p inj ker t ht base
  refine ⟨t, ht, same, base, law, frame, origin, translate, normal, ?_⟩
  exact (h23FrameRatio i p ker t ht frame translate normal
    (fun x y => algebraMap L ℂ ((μ x y).toMul : L))).mpr
      (fun x y => ⟨μ x y, law x y, rfl⟩)

#print axioms h23DenseFrame
end Q484.Height
