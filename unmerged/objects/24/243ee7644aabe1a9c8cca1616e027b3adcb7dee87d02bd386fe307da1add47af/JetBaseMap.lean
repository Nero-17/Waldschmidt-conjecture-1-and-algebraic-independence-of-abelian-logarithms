import Q484.CrystalFull.JetBaseData
import Q484.CrystalFull.JetConnectionRates

namespace Q484.CrystalFull
open MvPowerSeries
variable {σ F K : Type*} [Field F] [CharZero F] [NormedField K] [CharZero K]

theorem jetBase_map (φ : F →+* K) (p : Polynomial F) :
    MvPolynomial.map φ (basePolynomial p) = basePolynomial (p.map φ) := by
  unfold basePolynomial
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,Polynomial.map_add,map_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_pow,Polynomial.map_X,map_mul,Polynomial.aeval_C,map_pow,Polynomial.aeval_X,
      map_mul,map_mul,Polynomial.aeval_C,map_pow,Polynomial.aeval_X]
    change MvPolynomial.map φ (MvPolynomial.C a) * MvPolynomial.map φ
      (MvPolynomial.X false ^ n) = MvPolynomial.C (φ a) * _
    simp

theorem jetBase_mapReciprocal (φ : F →+* K) (Δ : Polynomial F) :
    MvPolynomial.map φ (baseReciprocal Δ) = baseReciprocal (Δ.map φ) := by
  simp only [baseReciprocal,map_mul,map_neg,map_pow,MvPolynomial.map_X,
    jetBase_map,Polynomial.derivative_map]

theorem jetBase_mapAlpha (φ : F →+* K) (A B : Polynomial F) :
    MvPolynomial.map φ (baseAlpha A B) = baseAlpha (A.map φ) (B.map φ) := by
  simp [baseAlpha,jetBase_map,Polynomial.derivative_map,Polynomial.map_ofNat]

theorem jetBase_mapBeta (φ : F →+* K) (A B : Polynomial F) :
    MvPolynomial.map φ (baseBeta A B) = baseBeta (A.map φ) (B.map φ) := by
  simp [baseBeta,jetBase_map,Polynomial.derivative_map,Polynomial.map_ofNat]

theorem jetBase_lift (w : Bool → PowerSeries K) (p : MvPolynomial Bool K) :
    MvPolynomial.aeval (jetULift (σ := σ) ∘ w) p = jetULift (MvPolynomial.aeval w p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C,MvPolynomial.aeval_C]
    exact (jetULift_C _).symm
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,hp,MvPolynomial.aeval_X,Function.comp_apply]

theorem jetBase_delta (Δ : Polynomial K) :
    jetULift (σ := σ) (Polynomial.aeval (PowerSeries.X : PowerSeries K) Δ) =
      Polynomial.aeval (X none : MvPowerSeries (Option σ) K) Δ := by
  let w : Bool → PowerSeries K := fun _ => PowerSeries.X
  simpa only [basePolynomial_eval,Function.comp_apply,w,jetULift_X] using
    (jetBase_lift (σ := σ) w (basePolynomial Δ)).symm

end Q484.CrystalFull
