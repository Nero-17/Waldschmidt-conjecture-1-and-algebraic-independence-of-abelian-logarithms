import Mathlib

namespace Q484.Crystal

open Matrix
variable {L ι : Type} [Field L]

/-- The two conjugate Betti columns give anti-invariant determinant and
conjugate dual rows. -/
theorem exceptionFourBettiRows (bar : L ≃+* L)
    (hb : ∀ a, bar (bar a) = a) (a b : L) :
    let P : Matrix (Fin 2) (Fin 2) L := !![a, bar a; b, bar b]
    bar P.det = -P.det ∧
      (∀ j, bar (P⁻¹ 0 j) = P⁻¹ 1 j) ∧ (∀ j, bar (P⁻¹ 1 j) = P⁻¹ 0 j) := by
  intro P
  have hd : bar P.det = -P.det := by
    simp [P, Matrix.det_fin_two, hb]
    <;> ring
  refine ⟨hd, ?_, ?_⟩ <;> intro j <;>
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
      map_mul, map_inv₀, hd] <;>
    fin_cases j <;> simp [Matrix.adjugate_fin_two, P, hb]
  all_goals rw [show bar a * b - a * bar b = -(a * bar b - bar a * b) by ring, inv_neg] <;> ring

/-- Right multiplication of the conjugate row by J. -/
def exceptionFourRowK (bar : L ≃+* L) (r : Fin 2 → L) : Fin 2 → L :=
  ![-bar (r 1), bar (r 0)]

theorem exceptionFourRowSwap (bar : L ≃+* L) (hb : ∀ a, bar (bar a) = a)
    (a b : L) :
    exceptionFourRowK bar ![a,b] = ![-bar b, bar a] ∧
    exceptionFourRowK bar ![-bar b, bar a] = -(![a,b] : Fin 2 → L) := by
  constructor
  · rfl
  · funext j
    fin_cases j <;> simp [exceptionFourRowK, hb]

/-- Coordinatewise conjugation of the scaled Betti readout. Each formerly
negative slot contributes one minus sign under the quaternionic involution. -/
theorem exceptionFourBettiConj (bar : L ≃+* L)
    (δ c : L) (hd : bar δ = -δ)
    (s t : Finset ι) {m : ℕ} (ht : t.card = m)
    (p q : ι → L) (hp : ∀ i, bar (p i) = q i) (hq : ∀ i, bar (q i) = p i) :
    bar (δ^m * c * (∏ i ∈ s, p i) * (∏ i ∈ t, q i)) =
      δ^m * bar c * (∏ i ∈ s, q i) * (∏ i ∈ t, -p i) := by
  have hneg : (∏ i ∈ t, -p i) = (-1:L)^m * ∏ i ∈ t, p i := by
    rw [← ht, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    simp
  rw [hneg]
  simp only [map_mul, map_pow, hd, map_prod, hp, hq]
  rw [show -δ = (-1 : L) * δ by simp, mul_pow]
  ring

/-- Equal positive and negative slot counts cancel the unknown torus scale. -/
theorem exceptionFourWeightZero (δ c d a b τ : L)
    (hd : d ≠ 0) (hτ : δ * a * b = τ)
    (s t : Finset ι) {m : ℕ} (hs : s.card = m) (ht : t.card = m)
    (p q : ι → L) :
    δ^m * c * (∏ i ∈ s, (a*d) * p i) * (∏ i ∈ t, (b*d⁻¹) * q i) =
      τ^m * (c * (∏ i ∈ s, p i) * (∏ i ∈ t, q i)) := by
  simp only [Finset.prod_mul_distrib, Finset.prod_const, hs, ht]
  have h : δ * (a*d) * (b*d⁻¹) = τ := by
    calc
      _ = (δ * a * b) * (d * d⁻¹) := by ring
      _ = τ := by rw [mul_inv_cancel₀ hd, mul_one, hτ]
  rw [← h, mul_pow, mul_pow]
  ring

#print axioms exceptionFourBettiRows
#print axioms exceptionFourRowSwap
#print axioms exceptionFourBettiConj
#print axioms exceptionFourWeightZero
end Q484.Crystal

