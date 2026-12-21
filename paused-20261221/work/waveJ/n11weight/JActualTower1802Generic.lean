import JActualTower1752Chart
namespace Q484.Curve
open AlgebraicGeometry CategoryTheory Q484.Geometry
attribute [local instance] sectionAlgebra

theorem tower1802Generic {F K : Type} [Field F] [Field K] [Algebra F K]
    (X : Over (Spec (.of F))) (U : X.left.Opens)
    [IsDomain Γ(X.left, U)] [Algebra Γ(X.left, U) K] [IsFractionRing Γ(X.left, U) K]
    [IsScalarTower F Γ(X.left, U) K]
    {Regular Fiber : Type*} [AddCommGroup Regular] [Module F Regular]
    [AddCommGroup Fiber] [Module F Fiber] [Module K Fiber] [IsScalarTower F K Fiber]
    {Sections : Type*} [AddCommGroup Sections] [Module Γ(X.left,U) Sections]
    [Module F Sections] [NoZeroSMulDivisors Γ(X.left,U) Sections]
    (restrict : Regular →ₗ[F] Sections) (dense : Function.Injective restrict)
    (localize : Sections →ₗ[F] Fiber)
    (zeroCriterion : ∀ x, localize x = 0 → ∃ s : Γ(X.left,U), s ≠ 0 ∧ s • x = 0)
    (dt : Fiber) (nonzero : dt ≠ 0)
    (regular : ∀ w, ∃ s : Γ(X.left,U), localize (restrict w) = algebraMap Γ(X.left,U) K s • dt) :
    ∃ trivialize : Regular →ₗ[F] Γ(X.left,U), Function.Injective trivialize ∧
      ∀ w s, trivialize w = s ↔ localize (restrict w) = algebraMap Γ(X.left,U) K s • dt := by
  have hi : Function.Injective localize := by
    intro x y h
    obtain ⟨s,hs,hxy⟩ := zeroCriterion (x-y) (by rw [map_sub,h,sub_self])
    exact sub_eq_zero.mp ((smul_eq_zero.mp hxy).resolve_left hs)
  exact tower1752Chart X U (localize.comp restrict) (hi.comp dense) dt nonzero regular

#print axioms tower1802Generic
end Q484.Curve
