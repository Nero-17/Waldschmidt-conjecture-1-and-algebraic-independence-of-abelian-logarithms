import DivActual
import JTreeAbel

namespace Q484.Curve
open Q484.Geometry
open scoped CategoryTheory.MonObj

theorem abel_curve_geometric_division
    {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed F]
    {A : AbelianVariety k} (milne : A.MilneFiniteFlat)
    {E : Type} [AddCommGroup E] (b : A.pointsOver F ≃+ E)
    {X Y V K : Type*} [AddCommGroup Y] [AddCommGroup V]
    [Field K] [Module K V] [CharZero K]
    (Γ : AddSubgroup E) (f : X → E)
    (q : E →+ Y) (onto : Function.Surjective q) (L : E →+ V)
    (kernel : ∀ a, q a = 0 → a ∈ logPreimage Γ L K)
    (o : X) {g : ℕ}
    (abel : Function.Surjective (fun D : Fin g → X => ∑ i, (f (D i) - f o)))
    (curve : (∀ x, q (f x) = q (f o)) ∨ Function.Surjective (q ∘ f))
    {p : ℕ} (hp : 0 < p) (branch : ∃ y : Y, y ≠ 0 ∧ p • y = 0) :
    Function.Surjective (q ∘ f) ∧ (commonZeros Γ f L K).Infinite :=
  abel_curve_division Γ f q onto L kernel o abel curve hp
    (Q484.JointCrystal.cm_div_actual milne b p hp) branch

end Q484.Curve
