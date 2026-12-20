import Q484.HeightFull.PointCoordinates
open scoped NumberField
namespace Q484.Height

namespace PointBiextension
variable {A C L : Type} [AddCommGroup A] [AddCommGroup C] [Field L] [Algebra L ℂ]
  (D : PointBiextension A L) (ι : A →+ C) (u : ℂ →+ C) (Λ η : ℤ × ℤ →+ ℂ)

structure PeriodCoordinates where
  value : ∀ b, D.H b → ℂ → ℂ → ℂ
  first : ∀ b x y z v w, ι b = u w → ι (D.π b x) = u z → ι (D.π b y) = u v →
    value b (x+y) (z+v) w = value b x z w * value b y v w
  second : ∀ (n : ℕ) b d h x z w, ι b = u w → ι (D.π b x) = u z →
    value d (D.power n b d h x) z (n • w) = value b x z w ^ n
  axisLeft : ∀ b m w, ι b = u w →
    value b (D.j b m) 0 w = algebraMap L ℂ (m.toMul : L)
  axisRight : ∀ x z, ι (D.π 0 x) = u z →
    value 0 x z 0 = algebraMap L ℂ ((D.trivial x).toMul : L)
  shiftLeft : ∀ b x z w v, ι b = u w → ι (D.π b x) = u z →
    value b x (z + Λ v) w = value b x z w * Complex.exp (-(η v * w))
  shiftRight : ∀ b x z w v, ι b = u w → ι (D.π b x) = u z →
    value b x z (w + Λ v) = value b x z w * Complex.exp (-(η v * z))

variable {D ι u Λ η} (V : D.PeriodCoordinates ι u Λ η)

def PeriodCoordinates.toCoordinates : D.Coordinates ι u Λ η where
  value := V.value
  first := V.first
  second := V.second
  origin b w hb := by
    have h := V.axisLeft b 0 w hb
    rw [map_zero] at h
    exact h.trans (map_one (algebraMap L ℂ))
  left b m v w hb := by
    have h := V.shiftLeft b (D.j b m) 0 w v hb (by
      rw [(D.ker b _).mpr ⟨m,rfl⟩, map_zero, map_zero])
    rw [zero_add] at h
    rw [h, V.axisLeft b m w hb, mul_assoc, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, mul_one]
  right x v z hx := by
    have h := V.shiftRight 0 x z 0 v (by rw [map_zero, map_zero]) hx
    rw [zero_add] at h
    rw [h, V.axisRight x z hx, mul_assoc, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, mul_one]

include V in
theorem PeriodCoordinates.basis_sign (N : ℕ) (hn : N ≠ 0) (t a : killedBy N A) (v w : ℤ × ℤ)
    (ht : ι t.val = u (Λ w / N)) (ha : ι a.val = u (Λ v / N))
    (E : ℤ) (he : η v * Λ w - η w * Λ v = 2 * Real.pi * Complex.I * E) :
    ∃ m, D.Ratio N t a m ∧ algebraMap L ℂ (m.toMul : L) =
      Complex.exp (2 * Real.pi * Complex.I * ((-E : ℤ) : ℂ) / N) :=
  D.cover_basis N t a (cover_of_coordinates V.toCoordinates N hn t a v w ht ha) E he

end PointBiextension

end Q484.Height
