import Q484.HeightFull.SigmaCocycle
import Q484.HeightFull.CoordinatePower

namespace Q484.Height.PointBiextension
noncomputable section
variable {A C L : Type} [AddCommGroup A] [AddCommGroup C] [Field L] [Algebra L ℂ]
  (D : PointBiextension A L) (ι : A →+ C) (u : ℂ →+ C)
  (S : ℂ → ℂ)

/-- Both multiplication rules in a fixed choice of elliptic logarithms.
Only the single meromorphic frame in each fibre is used. -/
structure RationalFrame where
  log : A → ℂ
  law : ∀ a, u (log a) = ι a
  coeff : ∀ b, D.H b → ℂ
  left : ∀ b m, coeff b (D.j b m) = algebraMap L ℂ (m.toMul : L)
  right : ∀ x, coeff 0 x = algebraMap L ℂ ((D.trivial x).toMul : L)
  first : ∀ b x y, coeff b (x+y) = coeff b x * coeff b y *
    sigmaMultiply S (log (D.π b x)) (log (D.π b y)) (log b)
  second : ∀ a b c h y, coeff c (D.sum a b c h y) =
    coeff a y.val.1 * coeff b y.val.2 * sigmaMultiply S (log a) (log b) (log (D.π a y.val.1))

variable {D ι u S} {Λ quasi : ℤ × ℤ →+ ℂ}
def RationalFrame.coordinates (F : D.RationalFrame ι u S)
    (h : SigmaPeriods S Λ quasi) (exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z)
    (rigid : ∀ b x, D.trivial (D.power 0 b 0 (zero_smul ℕ b) x) = 0)
    (next : ∀ (n : ℕ) b x,
      D.power (n+1) b ((n+1) • b) rfl x =
        D.sum (n • b) b ((n+1) • b) (succ_nsmul b n).symm
          ⟨(D.power n b _ rfl x, x), D.overBase n b _ rfl x⟩) :
    D.Coordinates ι u Λ quasi := by
  have nz (x y : ℂ) : sigmaInverse S x y ≠ 0 :=
    div_ne_zero (mul_ne_zero (h.nz _) (h.nz _)) (h.nz _)
  have symm (x y : ℂ) : sigmaInverse S x y = sigmaInverse S y x := by
    rw [sigmaInverse,sigmaInverse,add_comm x y,mul_comm]
  refine Coordinates.of_sum D ι u Λ quasi (fun b x z w => F.coeff b x * sigmaInverse S z w)
    ?_ ?_ ?_ ?_ ?_ rigid next
  · intro b w _
    have hz := F.left b 0
    rw [map_zero] at hz
    rw [hz,h.axis,mul_one]
    exact map_one _
  · intro b x y z v w hb hx hy
    rw [F.first,h.mult_replace u exactness ((F.law _).trans hx) ((F.law _).trans hy)
      ((F.law _).trans hb),sigmaMultiply,mul_assoc,div_mul_cancel₀ _ (nz _ _)]
    ring
  · intro b m v w _
    have e := h.left 0 w v
    rw [zero_add,h.axis,one_mul] at e
    rw [F.left,e,Complex.exp_neg,mul_assoc,inv_mul_cancel₀ (Complex.exp_ne_zero _),mul_one]
  · intro x v z _
    have e := h.right z 0 v
    rw [zero_add,symm z 0,h.axis,one_mul] at e
    rw [F.right,e,Complex.exp_neg,mul_assoc,inv_mul_cancel₀ (Complex.exp_ne_zero _),mul_one]
  · intro a b c eq y z v w ha hb hy
    rw [F.second,h.mult_replace u exactness ((F.law _).trans ha) ((F.law _).trans hb)
      ((F.law _).trans hy),sigmaMultiply,symm v z,symm w z,symm (v+w) z,
      mul_assoc,div_mul_cancel₀ _ (nz _ _)]
    ring

end
end Q484.Height.PointBiextension
