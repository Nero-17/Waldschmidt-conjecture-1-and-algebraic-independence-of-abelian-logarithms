import JActualTower1802Generic
namespace Q484.Curve
open AlgebraicGeometry CategoryTheory Q484.Geometry
attribute [local instance] sectionAlgebra

theorem tower1840Dense {F K : Type} [Field F] [Field K] [Algebra F K]
    (X : Over (Spec (.of F))) (U : X.left.Opens)
    [IsDomain Γ(X.left, U)] [Algebra Γ(X.left, U) K] [IsFractionRing Γ(X.left, U) K]
    [IsScalarTower F Γ(X.left, U) K]
    {Regular Fiber : Type*} [AddCommGroup Regular] [Module F Regular]
    [AddCommGroup Fiber] [Module F Fiber] [Module K Fiber] [IsScalarTower F K Fiber]
    {Sections : Type*} [AddCommGroup Sections] [Module Γ(X.left,U) Sections]
    [Module F Sections] [NoZeroSMulDivisors Γ(X.left,U) Sections]
    (restrict : Regular →ₗ[F] Sections) {R T Overlap : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup T] [Module F T] [Module R T] [NoZeroSMulDivisors R T]
    [AddCommGroup Overlap] [Module R Overlap]
    (other : Regular →ₗ[F] T)
    (separate : ∀ w, restrict w = 0 → other w = 0 → w = 0)
    (toOverlap : Sections →+ Overlap)
    (loc : T →ₗ[R] Overlap) (a : R) (ha : a ≠ 0)
    [IsLocalizedModule (Submonoid.powers a) loc]
    (glue : ∀ w, toOverlap (restrict w) = loc (other w))
    (localize : Sections →ₗ[F] Fiber)
    (zeroCriterion : ∀ x, localize x = 0 → ∃ s : Γ(X.left,U), s ≠ 0 ∧ s • x = 0)
    (dt : Fiber) (nonzero : dt ≠ 0)
    (regular : ∀ w, ∃ s : Γ(X.left,U), localize (restrict w) = algebraMap Γ(X.left,U) K s • dt) :
    ∃ trivialize : Regular →ₗ[F] Γ(X.left,U), Function.Injective trivialize ∧
      ∀ w s, trivialize w = s ↔ localize (restrict w) = algebraMap Γ(X.left,U) K s • dt := by
  have dense : Function.Injective restrict := by
    intro x y h
    apply sub_eq_zero.mp
    have hz : restrict (x-y) = 0 := by rw [map_sub,h,sub_self]
    apply separate _ hz
    have he : loc (other (x-y)) = loc 0 := by rw [← glue,hz,map_zero,map_zero]
    obtain ⟨⟨_,n,rfl⟩,hs⟩ := (IsLocalizedModule.eq_iff_exists (Submonoid.powers a) loc).mp he
    rw [smul_zero] at hs
    have he' : a ^ n • other (x-y) = 0 := hs
    exact (smul_eq_zero.mp he').resolve_left (pow_ne_zero n ha)
  exact tower1802Generic X U restrict dense localize zeroCriterion dt nonzero regular

#print axioms tower1840Dense
end Q484.Curve
