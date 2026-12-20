import Q484.HeightFull.PointCoordinates

namespace Q484.Height.PointBiextension
variable {A C L : Type} [AddCommGroup A] [AddCommGroup C] [Field L] [Algebra L ℂ]
  (D : PointBiextension A L) (ι : A →+ C) (u : ℂ →+ C) (Λ η : ℤ × ℤ →+ ℂ)

def Coordinates.of_sum
    (value : ∀ b, D.H b → ℂ → ℂ → ℂ)
    (origin : ∀ b w, ι b = u w → value b 0 0 w = 1)
    (first : ∀ b x y z v w, ι b = u w → ι (D.π b x) = u z → ι (D.π b y) = u v →
      value b (x+y) (z+v) w = value b x z w * value b y v w)
    (left : ∀ b m v w, ι b = u w →
      algebraMap L ℂ (m.toMul : L) = value b (D.j b m) (Λ v) w * Complex.exp (η v * w))
    (right : ∀ x v z, ι (D.π 0 x) = u z →
      algebraMap L ℂ ((D.trivial x).toMul : L) = value 0 x z (Λ v) * Complex.exp (η v * z))
    (secondSum : ∀ a b c h (y : baerFibre (D.π a) (D.π b)) z v w,
      ι a = u v → ι b = u w → ι (D.π a y.val.1) = u z →
      value c (D.sum a b c h y) z (v+w) = value a y.val.1 z v * value b y.val.2 z w)
    (rigid : ∀ b x, D.trivial (D.power 0 b 0 (zero_smul ℕ b) x) = 0)
    (next : ∀ (n : ℕ) b x,
      D.power (n+1) b ((n+1) • b) rfl x =
        D.sum (n • b) b ((n+1) • b) (succ_nsmul b n).symm
          ⟨(D.power n b _ rfl x, x), D.overBase n b _ rfl x⟩) :
    D.Coordinates ι u Λ η where
  value := value
  origin := origin
  first := first
  left := left
  right := right
  second := by
    intro n b d h x z w hb hx
    induction n generalizing d with
    | zero =>
      have hd : d = 0 := h.symm.trans (zero_smul ℕ b)
      subst hd
      rw [zero_smul ℕ w, pow_zero]
      have H := right (D.power 0 b 0 (zero_smul ℕ b) x) 0 z
        ((congrArg ι (D.overBase 0 b _ _ x)).trans hx)
      rw [rigid, map_zero Λ, map_zero η, zero_mul, Complex.exp_zero, mul_one] at H
      exact H.symm.trans (map_one (algebraMap L ℂ))
    | succ n ih =>
      subst d
      rw [next, succ_nsmul w n, secondSum _ _ _ _ _ _ _ _
        (by rw [map_nsmul, map_nsmul, hb]) hb
        ((congrArg ι (D.overBase n b _ rfl x)).trans hx)]
      exact congrArg (· * value b x z w) (ih _ rfl) |>.trans (pow_succ _ _).symm

end Q484.Height.PointBiextension
