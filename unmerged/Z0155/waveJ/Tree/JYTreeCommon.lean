import JXTreeDescent
import JWTreeDiff
import JTreeAbel

namespace Q484.Curve
open Q484.Geometry
open scoped CategoryTheory.MonObj

theorem commonZeros_of_geometric_quotient
    {k F C : Type} [Field k] [Field F] [Field C]
    [Algebra k F] [Algebra k C] [Algebra F C] [IsScalarTower k F C]
    [IsAlgClosed F] (quotient : AbelianVariety k) (milne : quotient.MilneFiniteFlat)
    {A X V K : Type*} [AddCommGroup A] [AddCommGroup V]
    [Field K] [Module K V] [CharZero K]
    (Γ : AddSubgroup A) (f : X → A) (q : A →+ quotient.pointsOver F)
    (onto : Function.Surjective q) (L : A →+ V)
    (kernel : ∀ a, q a = 0 → a ∈ logPreimage Γ L K)
    (subvariety : AddSubgroup A → Prop) (geometric : subvariety q.ker)
    (generates : ∀ H : AddSubgroup A, subvariety H →
      (∀ x y, f x - f y ∈ H) → H = ⊤)
    (curve : (∀ x y, q (f x) = q (f y)) ∨ Function.Surjective (q ∘ f))
    (branch : ∃ z : quotient.pointsOver C, z ≠ 0 ∧ (2 : ℕ) • z = 0) :
    Function.Surjective (q ∘ f) ∧
      (∀ x : X, (∃ n : ℕ, 0 < n ∧ n • q (f x) = 0) → x ∈ commonZeros Γ f L K) ∧
      (commonZeros Γ f L K).Infinite := by
  obtain ⟨y, hy, ht⟩ := quotient.two_origin_descent (F := F) milne branch
  letI : Nontrivial (quotient.pointsOver F) := ⟨⟨y, 0, hy⟩⟩
  apply commonZeros_of_difference_generation Γ f q onto L kernel subvariety geometric generates curve
  exact abel_torsion_from_division (p := 2) (by decide)
    (quotient.milne_surjective_over F milne 2 (by decide)) ⟨y, hy, ht⟩

end Q484.Curve
