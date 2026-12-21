import Q484.CrystalFull.JetShiftForm
import Q484.Crystal.TraceTransportPowerDeriv

namespace Q484.CrystalFull
open MvPowerSeries
variable {τ K : Type*} [NormedField K] [CharZero K]

theorem transportShift_partial (k : τ) (P : MvPolynomial τ K) :
    pderiv k (MvPolynomial.aeval (X : τ → MvPowerSeries τ K) P) =
      MvPolynomial.aeval (X : τ → MvPowerSeries τ K) (MvPolynomial.pderiv k P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    change pderiv k (MvPolynomial.aeval (X : τ → MvPowerSeries τ K)
      (algebraMap K (MvPolynomial τ K) a)) =
      MvPolynomial.aeval (X : τ → MvPowerSeries τ K)
        (MvPolynomial.pderiv k (algebraMap K (MvPolynomial τ K) a))
    rw [AlgHom.commutes,Derivation.map_algebraMap,Derivation.map_algebraMap,map_zero]
  | add P Q hp hq => simp only [map_add,hp,hq]
  | mul_X P i hp =>
    rw [map_mul,Derivation.leibniz,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,hp,MvPolynomial.aeval_X]
    by_cases h : i = k
    · subst i
      simp
    · simp [pderiv_X,MvPolynomial.pderiv_X,h,Ne.symm h,Pi.single_apply]

theorem transportShift_numerator (k : τ) (c A B : MvPolynomial τ K) :
    let v := MvPolynomial.aeval (X : τ → MvPowerSeries τ K)
    (jetShiftNumerator c A B k).map v = jetShiftForm (v c) (v A) (v B)
      (C (2:K)⁻¹) (C (4:K)⁻¹) (C (6:K)⁻¹)
      (pderiv k (v c)) (pderiv k (v A)) (pderiv k (v B)) := by
  intro v
  have h := jetShiftForm_map v.toRingHom c A B (MvPolynomial.C (2:K)⁻¹)
    (MvPolynomial.C (4:K)⁻¹) (MvPolynomial.C (6:K)⁻¹)
    (MvPolynomial.pderiv k c) (MvPolynomial.pderiv k A) (MvPolynomial.pderiv k B)
  have hc (a : K) : v.toRingHom (MvPolynomial.C a) = C a := MvPolynomial.aeval_C _ _
  rw [hc,hc,hc] at h
  unfold v
  rw [transportShift_partial,transportShift_partial,transportShift_partial]
  exact h

end Q484.CrystalFull
