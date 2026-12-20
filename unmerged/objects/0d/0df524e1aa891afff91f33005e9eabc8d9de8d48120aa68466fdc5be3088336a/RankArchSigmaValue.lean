import Q484.HeightFull.MarkedUnitSigma
import Q484.HeightFull.SigmaExtensionFrame

namespace Q484.Height.SigmaExtension
noncomputable section
variable {A L C : Type} [AddCommGroup A] [Field L] [Algebra L ℂ] [AddCommGroup C]
    (D : SigmaExtension A L) (S : ℂ → ℂ) (log : A → ℂ) (q : A)
    {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)

def rankArchValue (y : D.Point q) (z : ℂ) : ℂ :=
  algebraMap L ℂ (y.value.toMul : L) * sigmaInverse S z (log q)

theorem rankArchValue_section (a : A) (z : ℂ) :
    D.rankArchValue S log q (D.zeroSection q a) z = sigmaInverse S z (log q) := by
  change algebraMap L ℂ 1 * _ = _
  rw [map_one,one_mul]

include h
theorem rankArchValue_unit : D.rankArchValue S log q 0 0 = 1 := by
  change algebraMap L ℂ 1 * sigmaInverse S 0 (log q) = 1
  rw [map_one,h.axis,one_mul]

theorem rankArchValue_nz (y : D.Point q) (z : ℂ) : D.rankArchValue S log q y z ≠ 0 :=
  mul_ne_zero ((map_ne_zero_iff _ (algebraMap L ℂ).injective).mpr y.value.toMul.ne_zero)
    (div_ne_zero (mul_ne_zero (h.nz _) (h.nz _)) (h.nz _))

theorem rankArchValue_shift (y : D.Point q) (z : ℂ) (a : ℤ × ℤ) :
    D.rankArchValue S log q y (z + Λ a) =
      D.rankArchValue S log q y z * Complex.exp (-(quasi a * log q)) := by
  unfold rankArchValue
  rw [h.left,mul_assoc]

theorem rankArchValue_axis (m : Additive Lˣ) :
    D.rankArchValue S log q (D.model.j q m) 0 = algebraMap L ℂ (m.toMul : L) := by
  unfold rankArchValue
  rw [h.axis,mul_one]
  rfl

theorem rankArchValue_mul (ι : A →+ C) (u : ℂ →+ C)
    (exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z) (law : ∀ a, u (log a) = ι a)
    (realize : ∀ a b c, algebraMap L ℂ ((D.μ a b c).toMul : L) =
      sigmaMultiply S (log a) (log b) (log c))
    (y x : D.Point q) (z w : ℂ) (hz : u z = ι y.base) (hw : u w = ι x.base) :
    D.rankArchValue S log q (y+x) (z+w) =
      D.rankArchValue S log q y z * D.rankArchValue S log q x w * 1 := by
  have hn : sigmaInverse S (z+w) (log q) ≠ 0 :=
    div_ne_zero (mul_ne_zero (h.nz _) (h.nz _)) (h.nz _)
  unfold rankArchValue
  change algebraMap L ℂ (((y.value.toMul : L) * (x.value.toMul : L)) *
    ((D.μ y.base x.base q).toMul : L)) * _ = _
  rw [map_mul,map_mul,realize,h.mult_replace u exactness
    ((law y.base).trans hz.symm) ((law x.base).trans hw.symm) rfl,sigmaMultiply]
  field_simp

#print axioms rankArchValue_mul
#print axioms rankArchValue_section
#print axioms rankArchValue_axis
#print axioms rankArchValue_nz
#print axioms rankArchValue_shift
#print axioms rankArchValue_unit
end
end Q484.Height.SigmaExtension
