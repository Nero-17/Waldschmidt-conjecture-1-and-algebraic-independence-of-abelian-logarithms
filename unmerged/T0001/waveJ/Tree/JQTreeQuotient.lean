import JTreeDivision

namespace Q484.Curve
open Q484.Geometry
open scoped CategoryTheory.MonObj

noncomputable def geometricQuotientEquiv {A Y : Type*} [AddCommGroup A] [AddCommGroup Y]
    (q : A →+ Y) (hq : Function.Surjective q) (H : AddSubgroup A)
    (hH : ∀ a, q a = 0 ↔ a ∈ H) : (A ⧸ H) ≃+ Y := by
  have h : H = q.ker := by
    ext a
    exact (hH a).symm
  subst H
  exact QuotientAddGroup.quotientKerEquivOfSurjective q hq

theorem geometricQuotientTwo {A Y : Type*} [AddCommGroup A] [AddCommGroup Y]
    (q : A →+ Y) (H : AddSubgroup A) (hH : ∀ a, q a = 0 ↔ a ∈ H)
    (a : A) (ha : a ∉ H) (h2 : a + a ∈ H) :
    ∃ y : Y, y ≠ 0 ∧ (2 : ℕ) • y = 0 := by
  refine ⟨q a, fun h => ha ((hH a).mp h), ?_⟩
  rw [two_nsmul, ← map_add]
  exact (hH _).mpr h2

theorem two_from_card {Y : Type*} [AddCommGroup Y]
    (card : 1 < Nat.card {y : Y // (2 : ℕ) • y = 0}) :
    ∃ y : Y, y ≠ 0 ∧ (2 : ℕ) • y = 0 := by
  by_contra h
  have zero : ∀ y : Y, (2 : ℕ) • y = 0 → y = 0 := by
    intro y hy
    by_contra hn
    exact h ⟨y, hn, hy⟩
  letI : Subsingleton {y : Y // (2 : ℕ) • y = 0} :=
    ⟨fun x y => Subtype.ext
      ((zero x.val x.property).trans (zero y.val y.property).symm)⟩
  let e : {y : Y // (2 : ℕ) • y = 0} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨0, smul_zero _⟩
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _ }
  rw [Nat.card_congr e] at card
  simpa using card

theorem geometric_division_of_card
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
    (card : 1 < Nat.card {y : Y // (2 : ℕ) • y = 0}) :
    Function.Surjective (q ∘ f) ∧ (commonZeros Γ f L K).Infinite :=
  abel_curve_geometric_division milne b Γ f q onto L kernel o abel curve
    (by decide : 0 < (2 : ℕ)) (two_from_card card)
end Q484.Curve
