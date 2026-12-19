import Q484.Rank.D11Milne

namespace Q484.Rank
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped Classical CategoryTheory.MonObj
local notation "Ω" => AlgebraicClosure ℚ

def d11ChartIdeal23 (P : AbelianVariety ℚ) (R : CommRingCat.{0})
    (u : Spec R ⟶ P.variety.left) (H : AddSubgroup (P.pointsOver Ω)) : Ideal R where
  carrier := {a | ∀ x ∈ H, ∀ f : R ⟶ CommRingCat.of Ω,
    Spec.map f ≫ u = x.toMul.left → f a = 0}
  zero_mem' := by intro x hx f hf; rw [map_zero]
  add_mem' := by
    intro a b ha hb x hx f hf
    rw [map_add, ha x hx f hf, hb x hx f hf, add_zero]
  smul_mem' := by
    intro a b hb x hx f hf
    change f (a * b) = 0
    rw [map_mul, hb x hx f hf, mul_zero]

theorem d11_basic_ideal23 (P : AbelianVariety ℚ) (R : CommRingCat.{0})
    (u : Spec R ⟶ P.variety.left) (H : AddSubgroup (P.pointsOver Ω)) (a b : R) :
    a * b ∈ d11ChartIdeal23 P R u H ↔
      ∀ x ∈ H, ∀ f : R ⟶ CommRingCat.of Ω,
        Spec.map f ≫ u = x.toMul.left → f b ≠ 0 → f a = 0 := by
  constructor
  · intro h x hx f hf hb
    have he : f (a * b) = 0 := h x hx f hf
    rw [map_mul] at he
    exact (mul_eq_zero.mp he).resolve_right hb
  · intro h x hx f hf
    rw [map_mul]
    by_cases hb : f b = 0
    · rw [hb, mul_zero]
    · rw [h x hx f hf hb, zero_mul]

#print axioms d11_basic_ideal23
end Q484.Rank
