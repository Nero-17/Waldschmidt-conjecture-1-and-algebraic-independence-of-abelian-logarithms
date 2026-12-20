import Q484.HeightComplex.PointGrid
import Q484.HeightFull.SigmaRational
import Q484.HeightFull.SigmaLiftAdd

namespace Q484.Height.MarkedProjection
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

theorem gridSigmaRatio {S : ℂ → ℂ} {z q s t a c y : ℂ}
    (hz : S z ≠ 0) (hq : S q ≠ 0) (hplus : S (z+q) ≠ 0)
    (hc : y = s * c)
    (hl : Complex.exp (a - t*q) = c * sigmaInverse S z q) :
    y = Complex.exp a * (s * S (z+q) / (S z * S q) * Complex.exp (-(t*q))) := by
  simp only [sigmaInverse,sigmaLead,if_neg hz,if_neg hq,if_neg hplus] at hl
  calc
    y = s*c := hc
    _ = Complex.exp (a-t*q) * (s * S (z+q) / (S z * S q)) := by
      rw [hl]
      field_simp
    _ = _ := by rw [sub_eq_add_neg,Complex.exp_add]; ring

theorem gridRationalSigma {A C L : Type} [AddCommGroup A] [AddCommGroup C] [Field L]
    [Algebra L ℂ] {D : PointBiextension A L} {ι : A →+ C} {u : ℂ →+ C}
    {S : ℂ → ℂ} {Λ η : ℤ × ℤ →+ ℂ}
    (F : D.RationalFrame ι u S) (h : SigmaPeriods S Λ η)
    (exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z)
    (rigid : ∀ b x, D.trivial (D.power 0 b 0 (zero_smul ℕ b) x) = 0)
    (next : ∀ (n : ℕ) b x, D.power (n+1) b ((n+1) • b) rfl x =
      D.sum (n • b) b ((n+1) • b) (succ_nsmul b n).symm
        ⟨(D.power n b _ rfl x, x), D.overBase n b _ rfl x⟩)
    (b : A) (x : D.H b) {z q s t a y : ℂ}
    (hz : S z ≠ 0) (hq : S q ≠ 0) (hplus : S (z+q) ≠ 0)
    (hc : y = s * F.coeff b x)
    (hl : (F.coordinates h exactness rigid next).value b x z q = Complex.exp (a - t*q)) :
    y = Complex.exp a * (s * S (z+q) / (S z * S q) * Complex.exp (-(t*q))) :=
  gridSigmaRatio hz hq hplus hc hl.symm

theorem gridColumnExponential {a t q v w η y : ℂ} {j : ℕ}
    (ht : t = j * v + η)
    (ha : a = j * w + y) :
    (Complex.exp (w - v*q))^j * Complex.exp (-(η*q) + y) = Complex.exp (a-t*q) := by
  rw [← Complex.exp_nat_mul,← Complex.exp_add,ht,ha]
  congr 1
  ring

#print axioms gridRationalSigma
#print axioms gridColumnExponential
end Q484.Height.MarkedProjection
