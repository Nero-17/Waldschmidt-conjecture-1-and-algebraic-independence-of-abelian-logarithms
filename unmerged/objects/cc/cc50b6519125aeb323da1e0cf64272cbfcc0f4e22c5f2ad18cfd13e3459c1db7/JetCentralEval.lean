import Mathlib

namespace Q484.CrystalFull
open MvPowerSeries
variable {σ I F : Type*} [Field F]

theorem jetCentralMul {a b c e : MvPowerSeries (Option σ) F}
    (ha : ∀ d : Option σ →₀ ℕ, d none = 0 → coeff d a = coeff d b)
    (hc : ∀ d : Option σ →₀ ℕ, d none = 0 → coeff d c = coeff d e)
    (d : Option σ →₀ ℕ) (hd : d none = 0) :
    coeff d (a*c) = coeff d (b*e) := by
  classical
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have eq : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [← eq, Finsupp.add_apply] at hd
  rw [ha p.1 (by omega), hc p.2 (by omega)]

theorem jetCentralEval (g h : I → MvPowerSeries (Option σ) F)
    (hg : ∀ i (d : Option σ →₀ ℕ), d none = 0 → coeff d (g i) = coeff d (h i))
    (P : MvPolynomial I F) (d : Option σ →₀ ℕ) (hd : d none = 0) :
    coeff d (MvPolynomial.aeval g P) = coeff d (MvPolynomial.aeval h P) := by
  induction P using MvPolynomial.induction_on generalizing d with
  | C a => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp d hd, hq d hd]
  | mul_X p i hp =>
    rw [map_mul (MvPolynomial.aeval g), map_mul (MvPolynomial.aeval h), MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact jetCentralMul hp (hg i) d hd

theorem jetCentralX (d : Option σ →₀ ℕ) (hd : d none = 0) :
    coeff d (X none : MvPowerSeries (Option σ) F) = 0 := by
  classical
  rw [coeff_X, ite_eq_right]
  intro he
  simp [he] at hd

theorem jetCentralDelta (Δ : Polynomial F) (d : Option σ →₀ ℕ) (hd : d none = 0) :
    coeff d (Polynomial.aeval (X none : MvPowerSeries (Option σ) F) Δ) =
    coeff d (C (Δ.eval 0)) := by
  induction Δ using Polynomial.induction_on' generalizing d with
  | add p q hp hq =>
    rw [Polynomial.eval_add, map_add, map_add, map_add, map_add, hp d hd, hq d hd]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C,
      map_pow, Polynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    change coeff d (C a * (X none : MvPowerSeries (Option σ) F)^n) = _
    cases n with
    | zero => simp
    | succ n =>
      rw [pow_succ, ← mul_assoc]
      have hz := jetCentralMul (a := C a * (X none : MvPowerSeries (Option σ) F)^n)
        (b := C a * (X none : MvPowerSeries (Option σ) F)^n)
        (c := X none) (e := 0) (fun _ _ => rfl)
        (fun m hm => by rw [jetCentralX m hm, map_zero]) d hd
      simpa using hz

theorem jetCentralInv (Δ : Polynomial F) (hΔ : Δ.eval 0 ≠ 0)
    (d : Option σ →₀ ℕ) (hd : d none = 0) :
    coeff d ((Polynomial.aeval (X none : MvPowerSeries (Option σ) F) Δ)⁻¹) =
    coeff d (C ((Δ.eval 0)⁻¹)) := by
  let z := Polynomial.aeval (X none : MvPowerSeries (Option σ) F) Δ
  have hz : constantCoeff z = Δ.eval 0 := by
    simpa [coeff_zero_eq_constantCoeff, z] using jetCentralDelta (σ := σ) Δ 0 rfl
  have eq := jetCentralMul (jetCentralDelta (σ := σ) Δ) (c := z⁻¹) (e := z⁻¹)
    (fun _ _ => rfl) d hd
  change coeff d (z * z⁻¹) = coeff d (C (Δ.eval 0) * z⁻¹) at eq
  rw [MvPowerSeries.mul_inv_cancel z (by rw [hz]; exact hΔ), coeff_C_mul] at eq
  apply mul_left_cancel₀ hΔ
  rw [← coeff_C_mul d (C ((Δ.eval 0)⁻¹)) (Δ.eval 0), ← map_mul, mul_inv_cancel₀ hΔ, map_one]
  exact eq.symm

end Q484.CrystalFull


