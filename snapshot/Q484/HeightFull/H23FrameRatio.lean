import Q484.HeightFull.H23FrameCoord

namespace Q484.Height

theorem h23FrameRatio {L T A : Type} [Field L] [Algebra L ℂ]
    [AddCommGroup T] [AddCommGroup A]
    (i : Additive Lˣ →+ T) (p : T →+ A)
    (ker : ∀ y, p y = 0 ↔ ∃ m, i m = y)
    (s : A → T) (sec : ∀ x, p (s x) = x)
    (frame : T → ℂ)
    (translate : ∀ m y, frame (i m + y) = algebraMap L ℂ (m.toMul : L) * frame y)
    (normal : ∀ x, frame (s x) = 1)
    (C : A → A → ℂ) :
    (∀ y z, frame (y + z) = frame y * frame z * C (p y) (p z)) ↔
    ∀ x y, ∃ m, i m = s x + s y - s (x + y) ∧
      algebraMap L ℂ (m.toMul : L) = C x y := by
  have lift (y : T) : ∃ m, i m = y - s (p y) :=
    (ker _).mp (by rw [map_sub, sec, sub_self])
  constructor
  · intro product x y
    obtain ⟨m,hm⟩ := lift (s x + s y)
    rw [map_add, sec, sec] at hm
    refine ⟨m, hm, ?_⟩
    have h := product (s x) (s y)
    rw [sec, sec, normal, normal, one_mul, one_mul] at h
    rw [← h, ← sub_add_cancel (s x + s y) (s (x + y)), ← hm, translate, normal, mul_one]
  · intro ratio y z
    obtain ⟨m,hm⟩ := lift y
    obtain ⟨n,hn⟩ := lift z
    obtain ⟨r,hr,hc⟩ := ratio (p y) (p z)
    have eval (t : T) (a : Additive Lˣ) (ha : i a = t - s (p t)) :
        frame t = algebraMap L ℂ (a.toMul : L) := by
      have h := translate a (s (p t))
      rw [ha, sub_add_cancel, normal, mul_one] at h
      exact h
    have total : i (m + n + r) = y + z - s (p (y + z)) := by
      rw [map_add i, map_add i, hm, hn, hr, map_add p]
      abel
    rw [eval _ _ total, eval _ _ hm, eval _ _ hn, ← hc]
    change algebraMap L ℂ ((m.toMul : L) * (n.toMul : L) * (r.toMul : L)) = _
    rw [map_mul, map_mul]

#print axioms h23FrameRatio
end Q484.Height
