import JTreeDivision
import CMUse

namespace Q484.Curve
open Q484.Geometry Q484.JointCrystal Q484.Height Q484.Rank
open scoped CategoryTheory.MonObj

-- The rank-two torsion basis has the type used by BJoin, on the quotient itself.
theorem abel_branch_of_basis {Y : Type} [AddCommGroup Y] (l : Nat.Primes)
    (basis : killedBy l.val Y ≃+ (ZMod l.val × ZMod l.val)) :
    ∃ y : Y, y ≠ 0 ∧ l.val • y = 0 := by
  letI : Fact l.val.Prime := ⟨l.property⟩
  let t := basis.symm (1, 0)
  refine ⟨t.val, ?_, t.property⟩
  intro h
  have ht : t = 0 := Subtype.ext h
  have he : ((1, 0) : ZMod l.val × ZMod l.val) = 0 := by
    calc
      _ = basis t := (basis.apply_symm_apply _).symm
      _ = 0 := by rw [ht, map_zero]
  exact one_ne_zero (congrArg Prod.fst he)

theorem abel_curve_of_quotient_basis
    {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed F]
    {A : AbelianVariety k} (milne : A.MilneFiniteFlat)
    {E : Type} [AddCommGroup E] (b : A.pointsOver F ≃+ E)
    {X V K : Type*} {Y : Type} [AddCommGroup Y] [AddCommGroup V]
    [Field K] [Module K V] [CharZero K]
    (Γ : AddSubgroup E) (f : X → E)
    (q : E →+ Y) (onto : Function.Surjective q) (L : E →+ V)
    (kernel : ∀ a, q a = 0 → a ∈ logPreimage Γ L K)
    (o : X) {g : ℕ}
    (abel : Function.Surjective (fun D : Fin g → X => ∑ i, (f (D i) - f o)))
    (curve : (∀ x, q (f x) = q (f o)) ∨ Function.Surjective (q ∘ f))
    (l : Nat.Primes) (basis : killedBy l.val Y ≃+ (ZMod l.val × ZMod l.val)) :
    Function.Surjective (q ∘ f) ∧ (commonZeros Γ f L K).Infinite :=
  abel_curve_geometric_division milne b Γ f q onto L kernel o abel curve
    l.property.pos (abel_branch_of_basis l basis)

end Q484.Curve
