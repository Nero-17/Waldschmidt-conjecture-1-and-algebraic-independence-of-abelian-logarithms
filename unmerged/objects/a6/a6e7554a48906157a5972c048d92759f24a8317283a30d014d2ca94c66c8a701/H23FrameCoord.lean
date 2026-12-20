import Q484.HeightFull.H23Frame
namespace Q484.Height

theorem h23FrameCoord {L T A : Type} [Field L] [Algebra L ℂ]
    [AddCommGroup T] [AddCommGroup A]
    (i : Additive Lˣ →+ T) (p : T →+ A)
    (inj : Function.Injective i)
    (ker : ∀ y, p y = 0 ↔ ∃ m, i m = y)
    (s : A → T) (sec : ∀ x, p (s x) = x) (base : s 0 = 0) :
    ∃ frame : T → ℂ, frame 0 = 1 ∧
      (∀ m y, frame (i m + y) = algebraMap L ℂ (m.toMul : L) * frame y) ∧
      ∀ x, frame (s x) = 1 := by
  have existsCoord (y : T) : ∃ m, i m = y - s (p y) :=
    (ker _).mp (by rw [map_sub, sec, sub_self])
  choose c hc using existsCoord
  have hs (x : A) : c (s x) = 0 := by
    apply inj
    rw [hc, sec, sub_self, map_zero]
  have ht (m : Additive Lˣ) (y : T) : c (i m + y) = m + c y := by
    have hz : p (i m) = 0 := (ker _).mpr ⟨m,rfl⟩
    apply inj
    rw [hc, map_add p, hz, zero_add, map_add i, hc, add_sub_assoc]
  refine ⟨fun y => algebraMap L ℂ ((c y).toMul : L), ?_, ?_, ?_⟩
  · have h0 : c 0 = 0 := by simpa only [base] using hs 0
    change algebraMap L ℂ ((c 0).toMul : L) = 1
    rw [h0]
    exact map_one (algebraMap L ℂ)
  · intro m y
    change algebraMap L ℂ ((c (i m + y)).toMul : L) = _
    rw [ht]
    exact map_mul (algebraMap L ℂ) (m.toMul : L) ((c y).toMul : L)
  · intro x
    change algebraMap L ℂ ((c (s x)).toMul : L) = 1
    rw [hs]
    exact map_one (algebraMap L ℂ)

#print axioms h23FrameCoord
end Q484.Height
