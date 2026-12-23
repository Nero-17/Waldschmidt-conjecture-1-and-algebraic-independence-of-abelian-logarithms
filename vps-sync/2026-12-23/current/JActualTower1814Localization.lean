import JActualTower1802Generic
namespace Q484.Curve
open AlgebraicGeometry CategoryTheory Q484.Geometry
attribute [local instance] sectionAlgebra

theorem tower1814Localization {F K : Type} [Field F] [Field K] [Algebra F K]
    (X : Over (Spec (.of F))) (U : X.left.Opens)
    [IsDomain Γ(X.left, U)] [Algebra Γ(X.left, U) K] [IsFractionRing Γ(X.left, U) K]
    [IsScalarTower F Γ(X.left, U) K]
    {Regular Fiber : Type*} [AddCommGroup Regular] [Module F Regular]
    [AddCommGroup Fiber] [Module F Fiber] [Module K Fiber] [IsScalarTower F K Fiber]
    {Sections : Type*} [AddCommGroup Sections] [Module Γ(X.left,U) Sections]
    [Module F Sections] [NoZeroSMulDivisors Γ(X.left,U) Sections]
    (restrict : Regular →ₗ[F] Sections) (dense : Function.Injective restrict)
    (localize : Sections →ₗ[F] Fiber)
    [Module Γ(X.left,U) Fiber]
    (loc : Sections →ₗ[Γ(X.left,U)] Fiber)
    [IsLocalizedModule (nonZeroDivisors Γ(X.left,U)) loc]
    (agree : ∀ x, localize x = loc x)
    (dt : Fiber) (nonzero : dt ≠ 0)
    (regular : ∀ w, ∃ s : Γ(X.left,U), localize (restrict w) = algebraMap Γ(X.left,U) K s • dt) :
    ∃ trivialize : Regular →ₗ[F] Γ(X.left,U), Function.Injective trivialize ∧
      ∀ w s, trivialize w = s ↔ localize (restrict w) = algebraMap Γ(X.left,U) K s • dt := by
  refine tower1802Generic X U restrict dense localize ?_ dt nonzero regular
  intro x hx
  have he : loc x = loc 0 := by rw [← agree x, hx, map_zero]
  obtain ⟨s,hs⟩ := (IsLocalizedModule.eq_iff_exists (nonZeroDivisors Γ(X.left,U)) loc).mp he
  refine ⟨s.val, nonZeroDivisors.ne_zero s.property, ?_⟩
  rw [smul_zero] at hs
  exact hs

#print axioms tower1814Localization
end Q484.Curve
