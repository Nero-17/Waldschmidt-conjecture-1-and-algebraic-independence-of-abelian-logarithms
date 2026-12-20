import Q484.HeightFull.SigmaPeriods
namespace Q484.Height.PointBiextension
noncomputable section
variable {A C L : Type} [AddCommGroup A] [AddCommGroup C] [Field L] [Algebra L ℂ]
  (D : PointBiextension A L) (ι : A →+ C) (u : ℂ →+ C) (Λ quasi : ℤ × ℤ →+ ℂ)
  (S : ℂ → ℂ)

/-- Leading coefficient of the meromorphic frame at each algebraic point.
The coefficient is independent of the choice of complex logarithms. -/
structure FibreFrame where
  coeff : ∀ b, D.H b → ℂ
  left : ∀ b m, coeff b (D.j b m) = algebraMap L ℂ (m.toMul : L)
  right : ∀ x, coeff 0 x = algebraMap L ℂ ((D.trivial x).toMul : L)
  first : ∀ b x y z v w, ι b = u w → ι (D.π b x) = u z → ι (D.π b y) = u v →
    coeff b (x+y) = coeff b x * coeff b y *
      (sigmaInverse S z w * sigmaInverse S v w / sigmaInverse S (z+v) w)
  second : ∀ (n : ℕ) b d h x z w, ι b = u w → ι (D.π b x) = u z →
    coeff d (D.power n b d h x) = coeff b x ^ n *
      (sigmaInverse S z w ^ n / sigmaInverse S z (n • w))

variable {D ι u Λ quasi S}

def FibreFrame.periods (F : D.FibreFrame ι u S) (h : SigmaPeriods S Λ quasi) :
    D.PeriodCoordinates ι u Λ quasi where
  value b x z w := F.coeff b x * sigmaInverse S z w
  first b x y z v w hb hx hy := by
    have hne : sigmaInverse S (z+v) w ≠ 0 :=
      div_ne_zero (mul_ne_zero (h.nz _) (h.nz _)) (h.nz _)
    rw [F.first _ _ _ _ _ _ hb hx hy,mul_assoc,div_mul_cancel₀ _ hne]
    ring
  second n b d eq x z w hb hx := by
    have hne : sigmaInverse S z (n • w) ≠ 0 :=
      div_ne_zero (mul_ne_zero (h.nz _) (h.nz _)) (h.nz _)
    rw [F.second _ _ _ _ _ _ _ hb hx,mul_assoc,div_mul_cancel₀ _ hne,mul_pow]
  axisLeft b m w _ := by rw [F.left,h.axis,mul_one]
  axisRight x z _ := by
    rw [F.right,sigmaInverse,h.normalized,add_zero,mul_one,div_self (h.nz _),mul_one]
  shiftLeft b x z w v _ _ := by rw [h.left,mul_assoc]
  shiftRight b x z w v _ _ := by rw [h.right,mul_assoc]

end
end Q484.Height.PointBiextension
