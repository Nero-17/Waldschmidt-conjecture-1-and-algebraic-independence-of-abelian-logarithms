import Q484.CrystalFull.JetHorizontal
import Q484.CrystalFull.JetBaseFlow

namespace Q484.CrystalFull
open MvPowerSeries
variable {σ F : Type*} [Field F] [CharZero F]

noncomputable def basePolynomial (P : Polynomial F) : MvPolynomial Bool F :=
  Polynomial.aeval (MvPolynomial.X false : MvPolynomial Bool F) P

noncomputable def baseAlpha (A B : Polynomial F) : MvPolynomial Bool F :=
  basePolynomial (-A^2*A.derivative + 18*B*B.derivative) *
    MvPolynomial.X true * MvPolynomial.C (4:F)⁻¹

noncomputable def baseBeta (A B : Polynomial F) : MvPolynomial Bool F :=
  basePolynomial (-6*A*B.derivative + 9*A.derivative*B) *
    MvPolynomial.X true * MvPolynomial.C (2:F)⁻¹

noncomputable def baseReciprocal (Δ : Polynomial F) : MvPolynomial Bool F :=
  -basePolynomial Δ.derivative * MvPolynomial.X true ^ 2

variable {S : Type*} [CommRing S] [Algebra F S]

@[simp] theorem basePolynomial_eval (g : Bool → S) (P : Polynomial F) :
    MvPolynomial.aeval g (basePolynomial P) = Polynomial.aeval (g false) P := by
  rw [basePolynomial,← Polynomial.aeval_algHom_apply,MvPolynomial.aeval_X]

theorem baseFraction_eval (g : Bool → S) (P Δ : Polynomial F) (n : F) (hn : n ≠ 0)
    (hw : Polynomial.aeval (g false) Δ * g true = 1) :
    algebraMap F S n * Polynomial.aeval (g false) Δ *
      MvPolynomial.aeval g (basePolynomial P * MvPolynomial.X true * MvPolynomial.C n⁻¹) =
      Polynomial.aeval (g false) P := by
  rw [map_mul,map_mul,basePolynomial_eval,MvPolynomial.aeval_X,MvPolynomial.aeval_C]
  have hc : algebraMap F S n * algebraMap F S n⁻¹ = 1 := by
    rw [← map_mul,mul_inv_cancel₀ hn,map_one]
  calc
    _ = (algebraMap F S n * algebraMap F S n⁻¹) *
        (Polynomial.aeval (g false) Δ * g true) * Polynomial.aeval (g false) P := by ring
    _ = _ := by rw [hc,hw,one_mul,one_mul]

theorem baseConnection_eval (g : Bool → S) (A B : Polynomial F)
    (hw : Polynomial.aeval (g false) (A^3 - 27*B^2) * g true = 1) :
    4 * Polynomial.aeval (g false) (A^3 - 27*B^2) * MvPolynomial.aeval g (baseAlpha A B) =
      Polynomial.aeval (g false) (-A^2*A.derivative + 18*B*B.derivative) ∧
    2 * Polynomial.aeval (g false) (A^3 - 27*B^2) * MvPolynomial.aeval g (baseBeta A B) =
      Polynomial.aeval (g false) (-6*A*B.derivative + 9*A.derivative*B) := by
  constructor
  · simpa only [map_ofNat,baseAlpha] using baseFraction_eval g
      (-A^2*A.derivative + 18*B*B.derivative) _ 4 (by norm_num) hw
  · simpa only [map_ofNat,baseBeta] using baseFraction_eval g
      (-6*A*B.derivative + 9*A.derivative*B) _ 2 (by norm_num) hw

theorem baseReciprocal_flow (g : Bool → MvPowerSeries (Option σ) F) (Δ : Polynomial F)
    (hu : pderiv none (g false) = 1)
    (hw : Polynomial.aeval (g false) Δ * g true = 1) :
    pderiv none (g true) = MvPolynomial.aeval g (baseReciprocal Δ) := by
  rw [jet_base_flow _ _ Δ hu hw,baseReciprocal,map_mul,map_neg,map_pow,
    basePolynomial_eval,MvPolynomial.aeval_X]

end Q484.CrystalFull
