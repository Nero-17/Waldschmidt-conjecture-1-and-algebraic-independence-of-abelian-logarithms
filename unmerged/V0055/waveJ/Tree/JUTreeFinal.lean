import JUTreeGeometric
import JTreeDivision

namespace Q484.Curve
open Q484.Geometry
open scoped CategoryTheory.MonObj

theorem abel_curve_finite_chart_division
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
    {R S C W Z : Type*} [CommRing R] [CommRing S]
    [Algebra F R] [Algebra F S] [Algebra R S] [Module.Finite R S]
    [Field C] [Algebra F C] [AddCommGroup W] [Module ℚ W] [AddCommGroup Z]
    (φ : R →ₐ[F] S) (origin : R →ₐ[F] F) (hφ : ∀ r, algebraMap R S r = φ r)
    (p : (S →ₐ[F] F) → Y) (pc : (S →ₐ[F] C) → Z)
    (hp : Function.Injective p) (hpc : Function.Injective pc)
    (eqF : ∀ a : S →ₐ[F] F, a.comp φ = (Algebra.ofId F F).comp origin ↔
      (2 : ℕ) • p a = 0)
    (eqC : ∀ a : S →ₐ[F] C, a.comp φ = (Algebra.ofId F C).comp origin ↔
      (2 : ℕ) • pc a = 0)
    (cov : ∀ x : Y, (2 : ℕ) • x = 0 → ∃ a, p a = x)
    (covc : ∀ x : Z, (2 : ℕ) • x = 0 → ∃ a, pc a = x)
    (expMap : W →+ Z) [Module.Free ℤ expMap.ker] [Nontrivial expMap.ker] :
    Function.Surjective (q ∘ f) ∧ (commonZeros Γ f L K).Infinite :=
  abel_curve_geometric_division milne b Γ f q onto L kernel o abel curve
    (p := 2) (by decide)
    (geometric_two_from_finite_chart φ origin hφ p pc hp hpc eqF eqC cov covc expMap)

end Q484.Curve
