import Q484.TenBridge.D11CMSpec23

namespace Q484.TenBridge
open Q484.Geometry Q484.Local Q484.Curve Q484.Rank CategoryTheory AlgebraicGeometry
open MvPolynomial
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ

def d11CMratios23 (y : Bool) (P : Fin 3 → Ω) : Fin 2 → Ω :=
  if y then ![P 0 / P 1, P 2 / P 1] else ![P 0 / P 2, P 1 / P 2]

theorem d11CMpoint23 (y : Bool) (P Q : Fin 3 → Ω)
    (v : D11CMRing23 y →ₐ[Ω] Ω)
    (hp : P (if y then 1 else 2) ≠ 0)
    (hq : Q (if y then 1 else 2) ≠ 0)
    (a : ∀ k, v (Ideal.Quotient.mkₐ Ω (d11CMideal23 y) (X k)) =
      d11CMratios23 y P k)
    (b : ∀ k, v (d11CMpull23 y (Ideal.Quotient.mkₐ Ω (d11CMideal23 y) (X k))) =
      d11CMratios23 y Q k) :
    let R := ![(-algebraicI)^2 * P 0, (-algebraicI)^3 * P 1, P 2]
    ∃ j : Fin 3, Q j ≠ 0 ∧ R j ≠ 0 ∧ ∀ k, Q k / Q j = R k / R j := by
  have act (k : Fin 2) : d11CMratios23 y Q k =
      d11CMxy23 y (d11CMratios23 y P) k := by
    rw [← b k]
    exact (d11CMeval23 y v k).trans
      (congrArg (fun f => d11CMxy23 y f k) (funext a))
  have h₂ : (-algebraicI)^2 = -1 := by rw [neg_sq, algebraicI_sq]
  have h₃ : (-algebraicI)^3 = algebraicI := by rw [pow_succ, h₂, neg_one_mul, neg_neg]
  have hi : algebraicI ≠ 0 := by
    intro h
    have he := algebraicI_sq
    simp [h] at he
  have h0 := act 0
  have h1 := act 1
  simp only [h₂,h₃,neg_one_mul]
  cases y
  · change P 2 ≠ 0 at hp
    change Q 2 ≠ 0 at hq
    refine ⟨2,hq,hp,?_⟩
    intro k
    fin_cases k
    · change Q 0 / Q 2 = -P 0 / P 2
      rw [neg_div]
      exact h0
    · change Q 1 / Q 2 = algebraicI * P 1 / P 2
      rw [mul_div_assoc]
      exact h1
    · exact (div_self hq).trans (div_self hp).symm
  · change P 1 ≠ 0 at hp
    change Q 1 ≠ 0 at hq
    refine ⟨1,hq,mul_ne_zero hi hp,?_⟩
    intro k
    fin_cases k
    · change Q 0 / Q 1 = -P 0 / (algebraicI * P 1)
      change Q 0 / Q 1 = algebraicI * (P 0 / P 1) at h0
      rw [h0, ← mul_div_assoc, div_eq_div_iff hp (mul_ne_zero hi hp)]
      linear_combination P 0 * P 1 * algebraicI_sq
    · exact (div_self hq).trans (div_self (mul_ne_zero hi hp)).symm
    · change Q 2 / Q 1 = P 2 / (algebraicI * P 1)
      change Q 2 / Q 1 = -algebraicI * (P 2 / P 1) at h1
      rw [h1, ← mul_div_assoc, div_eq_div_iff hp (mul_ne_zero hi hp)]
      linear_combination -P 2 * P 1 * algebraicI_sq

#print axioms d11CMpoint23
end
end Q484.TenBridge
