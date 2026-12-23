import JActualTower1752Chart
import Mathlib.Algebra.Module.LocalizedModule.Basic
namespace Q484.Curve
open AlgebraicGeometry CategoryTheory Q484.Geometry
attribute [local instance] sectionAlgebra

theorem n49Recovery157Cond {F K : Type} [Field F] [Field K] [Algebra F K]
    (X : Over (Spec (.of F))) (U : X.left.Opens)
    [IsDomain Γ(X.left, U)] [Algebra Γ(X.left, U) K] [IsFractionRing Γ(X.left, U) K]
    [IsScalarTower F Γ(X.left, U) K]
    {Regular Fiber : Type*} [AddCommGroup Regular] [Module F Regular]
    [AddCommGroup Fiber] [Module F Fiber] [Module K Fiber] [IsScalarTower F K Fiber]
    {Sections : Type*} [AddCommGroup Sections] [Module Γ(X.left,U) Sections]
    [Module F Sections] [NoZeroSMulDivisors Γ(X.left,U) Sections]
    (restrict : Regular →ₗ[F] Sections) (dense : Function.Injective restrict)
    [Module Γ(X.left,U) Fiber] [IsScalarTower F Γ(X.left,U) Fiber]
    [IsScalarTower F Γ(X.left,U) Sections]
    (localize : Sections →ₗ[Γ(X.left,U)] Fiber)
    [IsLocalizedModule (nonZeroDivisors Γ(X.left,U)) localize]
    (dt : Fiber) (nonzero : dt ≠ 0)
    (regular : ∀ w, ∃ s : Γ(X.left,U), localize (restrict w) = algebraMap Γ(X.left,U) K s • dt) :
    ∃ trivialize : Regular →ₗ[F] Γ(X.left,U), Function.Injective trivialize ∧
      ∀ w s, trivialize w = s ↔ localize (restrict w) = algebraMap Γ(X.left,U) K s • dt := by
  have hi : Function.Injective localize := by
    intro x y h
    have hz : localize (x - y) = 0 := by rw [map_sub,h,sub_self]
    obtain ⟨s,hzero⟩ := (IsLocalizedModule.eq_zero_iff
      (nonZeroDivisors Γ(X.left,U)) localize).mp hz
    have hs : (s : Γ(X.left,U)) ≠ 0 := nonZeroDivisors.ne_zero s.property
    have hxy : (s : Γ(X.left,U)) • (x - y) = 0 := hzero
    exact sub_eq_zero.mp ((smul_eq_zero.mp hxy).resolve_left hs)
  exact tower1752Chart X U ((localize.restrictScalars F).comp restrict) (hi.comp dense) dt nonzero regular

#print axioms n49Recovery157Cond
end Q484.Curve
