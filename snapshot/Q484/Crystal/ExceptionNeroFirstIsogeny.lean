import Mathlib

namespace Q484.Crystal.NeroFirstCopy

local notation "M₂" => Matrix (Fin 2) (Fin 2)

theorem firstCupDegree {E V : Type} [Field E] [AddCommGroup V] [Module E V]
    (cup : V →ₗ[E] V →ₗ[E] E) (x y : V)
    (alt : ∀ z, cup z z = 0) (unit : cup x y = 1)
    (A : M₂ E) (m : ℕ)
    (deg : cup (A 0 0 • x + A 0 1 • y) (A 1 0 • x + A 1 1 • y) = (m : E)^2) :
    A.det = (m : E)^2 := by
  have skew : cup y x = -1 := by
    have h := alt (x+y)
    simp only [map_add, LinearMap.add_apply, alt, unit, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using h)
  rw [Matrix.det_fin_two, ← deg]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, alt, unit, skew]
  ring

theorem firstIsogeny {E : Type} [Field E] [CharZero E]
    (σ : E →+* ℂ) (A : M₂ E) (R : M₂ ℤ) (m : ℕ) (hm : m ≠ 0)
    (hA : A.det = (m : E)^2)
    (Ω Ω' : M₂ ℂ) (hΩ : Ω.det ≠ 0) (same : Ω'.det = Ω.det)
    (period : A.map σ * Ω = Ω' * R.map (Int.castRingHom ℂ)) :
    let a := (m : E)⁻¹ • A
    let r := (m : ℚ)⁻¹ • R.map (Int.castRingHom ℚ)
    a.det = 1 ∧ r.det = 1 ∧ a.map σ * Ω = Ω' * r.map (Rat.castHom ℂ) := by
  intro a r
  have ha : a.det = 1 := by
    rw [show a = (m : E)⁻¹ • A from rfl, Matrix.det_smul, Fintype.card_fin,
      hA, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 (by exact_mod_cast hm))]
  have hp : a.map σ * Ω = Ω' * r.map (Rat.castHom ℂ) := by
    have la : a.map σ = (m : ℂ)⁻¹ • A.map σ := by
      ext i j
      simp [a, Matrix.map_apply]
    have lr : r.map (Rat.castHom ℂ) = (m : ℂ)⁻¹ • R.map (Int.castRingHom ℂ) := by
      ext i j
      simp [r, Matrix.map_apply]
    rw [la, lr, Matrix.smul_mul, Matrix.mul_smul, period]
  refine ⟨ha, ?_, hp⟩
  have h := congrArg Matrix.det hp
  have h1 : (a.map σ).det = σ a.det := by simp [Matrix.det_fin_two]
  have h2 : (r.map (Rat.castHom ℂ)).det = (Rat.castHom ℂ) r.det := by
    simp [Matrix.det_fin_two]
  rw [Matrix.det_mul, Matrix.det_mul, same, h1, h2, ha, map_one, one_mul] at h
  apply (Rat.castHom ℂ).injective
  rw [map_one]
  exact mul_left_cancel₀ hΩ (h.symm.trans (mul_one _).symm)

def firstDenominator : Fin 4 → ℕ := ![5,1,5,14]

theorem firstDenominator_ne (j : Fin 4) : firstDenominator j ≠ 0 := by
  fin_cases j <;> decide

theorem firstIsogenyFamily {I E : Type} [Field E] [CharZero E]
    (σ : E →+* ℂ) (A : I × Fin 4 → M₂ E) (R : I × Fin 4 → M₂ ℤ)
    (hA : ∀ l, (A l).det = (firstDenominator l.2 : E)^2)
    (Ω : I → M₂ ℂ) (Ω' : I × Fin 4 → M₂ ℂ)
    (hΩ : ∀ i, (Ω i).det ≠ 0) (same : ∀ l, (Ω' l).det = (Ω l.1).det)
    (period : ∀ l, (A l).map σ * Ω l.1 = Ω' l * (R l).map (Int.castRingHom ℂ)) :
    let a := fun l : I × Fin 4 => (firstDenominator l.2 : E)⁻¹ • A l
    let r := fun l : I × Fin 4 => (firstDenominator l.2 : ℚ)⁻¹ • (R l).map (Int.castRingHom ℚ)
    (∀ l, (a l).det = 1) ∧ (∀ l, (r l).det = 1) ∧
    ∀ l, (a l).map σ * Ω l.1 = Ω' l * (r l).map (Rat.castHom ℂ) := by
  have h (l : I × Fin 4) := firstIsogeny σ (A l) (R l) _ (firstDenominator_ne l.2)
    (hA l) (Ω l.1) (Ω' l) (hΩ l.1) (same l) (period l)
  exact ⟨fun l => (h l).1, fun l => (h l).2.1, fun l => (h l).2.2⟩

#print axioms firstCupDegree
#print axioms firstIsogenyFamily
end Q484.Crystal.NeroFirstCopy
