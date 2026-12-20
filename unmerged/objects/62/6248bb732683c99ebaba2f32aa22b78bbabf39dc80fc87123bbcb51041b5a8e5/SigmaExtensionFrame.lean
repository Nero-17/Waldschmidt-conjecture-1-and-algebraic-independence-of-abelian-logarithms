import Q484.HeightFull.SigmaExtensionPower
import Q484.HeightFull.SigmaRational

namespace Q484.Height.SigmaExtension
variable {A L C : Type} [AddCommGroup A] [AddCommGroup C] [Field L]
  (E : SigmaExtension A L)

theorem rigid (b : A) (x : E.model.H b) :
    E.model.trivial (E.model.power 0 b 0 (zero_smul ℕ b) x) = 0 := by
  change (0:ℕ) • (show E.Point b from x).value + E.correction 0 b _ = 0
  rw [zero_smul, correction, zero_add]

theorem next (n : ℕ) (b : A) (x : E.model.H b) :
    E.model.power (n+1) b ((n+1) • b) rfl x =
      E.model.sum (n • b) b ((n+1) • b) (succ_nsmul b n).symm
        ⟨(E.model.power n b _ rfl x, x), E.model.overBase n b _ rfl x⟩ := by
  let y : E.Point b := x
  apply Point.ext
  · rfl
  · change (n+1) • y.value + E.correction (n+1) b y.base =
      n • y.value + E.correction n b y.base + y.value + E.μ (n • b) b y.base
    rw [correction, succ_nsmul]
    abel

variable [Algebra L ℂ] (ι : A →+ C) (u : ℂ →+ C) (S : ℂ → ℂ)
    (log : A → ℂ) (law : ∀ a, u (log a) = ι a)
    (realize : ∀ a b c, algebraMap L ℂ ((E.μ a b c).toMul : L) =
      sigmaMultiply S (log a) (log b) (log c))

noncomputable def rationalFrame : E.model.RationalFrame ι u S where
  log := log
  law := law
  coeff b x := algebraMap L ℂ ((show E.Point b from x).value.toMul : L)
  left _ _ := rfl
  right _ := rfl
  first b x y := by
    let v : E.Point b := x
    let w : E.Point b := y
    change algebraMap L ℂ (((v.value.toMul : L) * (w.value.toMul : L)) *
      ((E.μ v.base w.base b).toMul : L)) = _
    rw [map_mul, map_mul, realize]
    rfl
  second a b c h z := by
    let v : E.Point a := z.val.1
    let w : E.Point b := z.val.2
    change algebraMap L ℂ (((v.value.toMul : L) * (w.value.toMul : L)) *
      ((E.μ a b v.base).toMul : L)) = _
    rw [map_mul, map_mul, realize]
    rfl

noncomputable def coordinates {Λ quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S Λ quasi) (exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z) :
    E.model.Coordinates ι u Λ quasi :=
  (E.rationalFrame ι u S log law realize).coordinates h exactness E.rigid E.next

end Q484.Height.SigmaExtension
