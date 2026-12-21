import JMTreeHalf
namespace Q484.Curve
theorem half_vanishes_on_kernel {A Y : Type*} [AddCommGroup A] [AddCommGroup Y]
    (H : AddSubgroup A) (q r : A →+ Y)
    (ker : ∀ a ∈ H, q a = 0)
    (div : ∀ a ∈ H, ∃ b ∈ H, (2 : ℕ) • b = a)
    (half : ∀ a, (2 : ℕ) • r a = q a) :
    ∀ a ∈ H, r a = 0 := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := div a ha
  rw [map_nsmul, half, ker b hb]

theorem half_period_nonzero {V Y : Type*} [AddCommGroup V] [AddCommGroup Y]
    (q : V →+ Y) (b : V) (period : q ((2 : ℕ) • b) = 0)
    (coord : q.ker →+ ℤ) (primitive : coord ⟨(2 : ℕ) • b, period⟩ = 1) :
    q b ≠ 0 ∧ (2 : ℕ) • q b = 0 := by
  refine ⟨?_, by rw [← map_nsmul]; exact period⟩
  intro hb
  let t : q.ker := ⟨b, hb⟩
  have he : (2 : ℕ) • t = (⟨(2 : ℕ) • b, period⟩ : q.ker) := Subtype.ext rfl
  have h := congrArg coord he
  rw [map_nsmul, primitive, two_nsmul] at h
  omega
end Q484.Curve
