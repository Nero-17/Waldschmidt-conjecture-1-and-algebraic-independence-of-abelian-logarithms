import Q484.CrystalFull.JetShiftForm
import Q484.CrystalFull.JetStandardBase

namespace Q484.CrystalFull
open PowerSeries
variable {K F σ : Type*} [NormedField K] [CharZero K] [Field F] [CharZero F]

theorem jetShiftForm_clear (c A B α β : PowerSeries K)
    (ha : (A^3-27*B^2)*α = (-A^2*derivative A+18*B*derivative B)*C (4:K)⁻¹)
    (hb : (A^3-27*B^2)*β = (-6*A*derivative B+9*derivative A*B)*C (2:K)⁻¹) :
    jetShiftForm c A B (C (2:K)⁻¹) (C (4:K)⁻¹) (C (6:K)⁻¹)
      (derivative c) (derivative A) (derivative B) =
      (A^3-27*B^2) • jetShiftLongConnection c α β (A*C (2:K)⁻¹*β*C (6:K)⁻¹) := by
  unfold jetShiftForm
  dsimp only
  rw [← ha,← hb]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [jetShiftLongConnection] <;> ring

theorem jetShift_aeval_diff (P : Polynomial K) :
    derivative (Polynomial.aeval (X : PowerSeries K) P) =
      Polynomial.aeval (X : PowerSeries K) P.derivative := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add,map_add,hP,hQ,Polynomial.derivative_add,map_add]
  | monomial n a =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.derivative_mul,
      Polynomial.derivative_C,Polynomial.derivative_X_pow,map_add,map_mul,map_zero,
      map_pow,map_natCast,Polynomial.aeval_X,Polynomial.aeval_C]
    change derivative (C a * X^n) = _
    simp [Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,derivative_X,derivative_C]

theorem jetShift_standard_clear (φ : F →+* K) (A B : Polynomial F)
    (h : (A^3-27*B^2).eval 0 ≠ 0) (c : PowerSeries K) :
    let r := jetStandardBase (σ:=σ) φ A B h
    let x := Polynomial.aeval (X : PowerSeries K) (A.map φ)
    let y := Polynomial.aeval (X : PowerSeries K) (B.map φ)
    x^3-27*y^2 ≠ 0 ∧
    jetShiftForm c x y (C (2:K)⁻¹) (C (4:K)⁻¹) (C (6:K)⁻¹)
      (derivative c) (derivative x) (derivative y) =
      (x^3-27*y^2) • jetShiftLongConnection c r.α r.β r.k := by
  intro r x y
  let Δ := (A^3-27*B^2).map φ
  have hd : Δ.eval 0 ≠ 0 := by
    have e : Δ.eval 0 = φ ((A^3-27*B^2).eval 0) := by
      let T := A^3-27*B^2
      simpa using (Polynomial.eval_map_apply φ T (0:F))
    rw [e]
    exact (map_ne_zero φ).mpr h
  let g := jetDiscSeries Δ
  have e : Δ = (A.map φ)^3-27*(B.map φ)^2 := by simp [Δ,Polynomial.map_ofNat]
  have hw : Polynomial.aeval (g false) ((A.map φ)^3-27*(B.map φ)^2) * g true = 1 := by
    rw [← e]
    exact jetDisc_product Δ hd
  obtain ⟨ha,hb⟩ := baseConnection_eval g (A.map φ) (B.map φ) hw
  simp only [map_sub,map_add,map_mul,map_neg,map_pow,map_ofNat] at ha hb hw
  change (x^3-27*y^2)*g true = 1 at hw
  refine ⟨left_ne_zero_of_mul_eq_one hw,jetShiftForm_clear c x y r.α r.β ?_ ?_⟩
  · unfold x y
    rw [jetShift_aeval_diff,jetShift_aeval_diff]
    have h4 : (4:PowerSeries K)*C (4:K)⁻¹ = 1 := by
      rw [← map_ofNat C 4,← map_mul,mul_inv_cancel₀ (by norm_num : (4:K) ≠ 0),map_one]
    rw [← show 4*(x^3-27*y^2)*r.α =
      -x^2*Polynomial.aeval X (A.map φ).derivative+18*y*Polynomial.aeval X (B.map φ).derivative from ha]
    linear_combination -(x^3-27*y^2)*r.α*h4
  · unfold x y
    rw [jetShift_aeval_diff,jetShift_aeval_diff]
    have h2 : (2:PowerSeries K)*C (2:K)⁻¹ = 1 := by
      rw [← map_ofNat C 2,← map_mul,mul_inv_cancel₀ (by norm_num : (2:K) ≠ 0),map_one]
    rw [← show 2*(x^3-27*y^2)*r.β =
      -6*x*Polynomial.aeval X (B.map φ).derivative+9*Polynomial.aeval X (A.map φ).derivative*y from hb]
    linear_combination -(x^3-27*y^2)*r.β*h2

end Q484.CrystalFull
