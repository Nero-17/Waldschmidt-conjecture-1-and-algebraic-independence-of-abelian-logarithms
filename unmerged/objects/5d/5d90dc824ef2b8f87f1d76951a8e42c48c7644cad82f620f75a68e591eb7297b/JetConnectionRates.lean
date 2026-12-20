import Q484.CrystalFull.JetConnection
namespace Q484.CrystalFull
variable {F K : Type*} [Field F] [CharZero F] [Field K] [CharZero K] [Algebra F K]

theorem jetConnection_rates (D : Derivation F K K) (g : Bool → K)
    (A B : Polynomial F) (hu : D (g false) = 1)
    (hw : Polynomial.aeval (g false) (A^3 - 27*B^2) * g true = 1) :
    let a := Polynomial.aeval (g false) A
    let b := Polynomial.aeval (g false) B
    let α := MvPolynomial.aeval g (baseAlpha A B)
    let β := MvPolynomial.aeval g (baseBeta A B)
    a^3 - 27*b^2 ≠ 0 ∧ D a = -4*α*a-6*β*b ∧ D b = -6*α*b-β*a^2/3 := by
  intro a b α β
  obtain ⟨ha,hb⟩ := baseConnection_eval g A B hw
  simp only [map_sub,map_add,map_mul,map_pow,map_neg,map_ofNat] at ha hb hw
  have hn : a^3-27*b^2 ≠ 0 := left_ne_zero_of_mul_eq_one hw
  have da : D a = Polynomial.aeval (g false) A.derivative := by
    rw [show a = Polynomial.aeval (g false) A from rfl,Derivation.map_aeval,hu,smul_eq_mul,mul_one]
  have db : D b = Polynomial.aeval (g false) B.derivative := by
    rw [show b = Polynomial.aeval (g false) B from rfl,Derivation.map_aeval,hu,smul_eq_mul,mul_one]
  change 4*(a^3-27*b^2)*α = -a^2*Polynomial.aeval (g false) A.derivative +
    18*b*Polynomial.aeval (g false) B.derivative at ha
  change 2*(a^3-27*b^2)*β = -6*a*Polynomial.aeval (g false) B.derivative +
    9*Polynomial.aeval (g false) A.derivative*b at hb
  refine ⟨hn,?_,?_⟩
  · rw [da]
    apply mul_left_cancel₀ hn
    linear_combination a*ha + 3*b*hb
  · rw [db]
    apply mul_left_cancel₀ hn
    linear_combination 3*b*ha/2 + a^2*hb/6

end Q484.CrystalFull
