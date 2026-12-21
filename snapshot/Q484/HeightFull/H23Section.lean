import Q484.HeightFull.H23FrameExact

namespace Q484.Height

theorem h23Section {T A : Type} [AddCommGroup T] [AddCommGroup A]
    (p : T →+ A) (onto : Function.Surjective p) :
    ∃ s : A → T, (∀ x, p (s x) = x) ∧ s 0 = 0 := by
  choose t ht using onto
  refine ⟨fun x => t x - t 0, ?_, sub_self _⟩
  intro x
  rw [map_sub, ht, ht, sub_zero]

theorem h23SectionFrame {L T A : Type} [Field L] [Algebra L ℂ]
    [AddCommGroup T] [AddCommGroup A]
    (i : Additive Lˣ →+ T) (p : T →+ A)
    (inj : Function.Injective i) (onto : Function.Surjective p)
    (ker : ∀ y, p y = 0 ↔ ∃ m, i m = y) :
    ∃ s : A → T, (∀ x, p (s x) = x) ∧ s 0 = 0 ∧
      ∃ frame : T → ℂ, frame 0 = 1 ∧
        (∀ m y, frame (i m + y) = algebraMap L ℂ (m.toMul : L) * frame y) ∧
        ∀ x, frame (s x) = 1 := by
  obtain ⟨s, sec, base⟩ := h23Section p onto
  exact ⟨s, sec, base, h23FrameCoord i p inj ker s sec base⟩

#print axioms h23Section
#print axioms h23SectionFrame
end Q484.Height
