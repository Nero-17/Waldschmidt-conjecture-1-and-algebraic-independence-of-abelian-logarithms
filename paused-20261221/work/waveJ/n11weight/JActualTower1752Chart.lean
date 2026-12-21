import JActualTower1728Regular
namespace Q484.Curve
open AlgebraicGeometry CategoryTheory Q484.Geometry
attribute [local instance] sectionAlgebra

theorem tower1752Chart {F K : Type} [Field F] [Field K] [Algebra F K]
    (X : Over (Spec (.of F))) (U : X.left.Opens)
    [IsDomain Γ(X.left, U)] [Algebra Γ(X.left, U) K] [IsFractionRing Γ(X.left, U) K]
    [IsScalarTower F Γ(X.left, U) K]
    {Regular Fiber : Type*} [AddCommGroup Regular] [Module F Regular]
    [AddCommGroup Fiber] [Module F Fiber] [Module K Fiber] [IsScalarTower F K Fiber]
    (generic : Regular →ₗ[F] Fiber) (inj : Function.Injective generic)
    (dt : Fiber) (nonzero : dt ≠ 0)
    (regular : ∀ w, ∃ s : Γ(X.left,U), generic w = algebraMap Γ(X.left,U) K s • dt) :
    ∃ trivialize : Regular →ₗ[F] Γ(X.left,U), Function.Injective trivialize ∧
      ∀ w s, trivialize w = s ↔ generic w = algebraMap Γ(X.left,U) K s • dt := by
  classical
  choose coeff hc using regular
  let expansion : Γ(X.left,U) →ₗ[F] Fiber :=
    ((LinearMap.toSpanSingleton K Fiber dt).restrictScalars F).comp (IsScalarTower.toAlgHom F Γ(X.left,U) K).toLinearMap
  have cancel : Function.Injective expansion := by
    intro x y h
    change algebraMap Γ(X.left,U) K x • dt = algebraMap Γ(X.left,U) K y • dt at h
    apply IsFractionRing.injective Γ(X.left,U) K
    apply sub_eq_zero.mp
    have hz : (algebraMap Γ(X.left,U) K x - algebraMap Γ(X.left,U) K y) • dt = 0 := by
      rw [sub_smul, h, sub_self]
    exact (smul_eq_zero.mp hz).resolve_right nonzero
  have h : ∀ w, expansion (coeff w) = generic w := fun w => (hc w).symm
  let trivialize : Regular →ₗ[F] Γ(X.left,U) :=
    { toFun := coeff
      map_add' := by
        intro x y
        apply cancel
        rw [h, map_add, map_add, h, h]
      map_smul' := by
        intro c x
        apply cancel
        change expansion (coeff (c • x)) = expansion (c • coeff x)
        rw [h, map_smul, map_smul, h] }
  refine ⟨trivialize, ?_, ?_⟩
  · intro x y he
    apply inj
    rw [hc x, hc y]
    change coeff x = coeff y at he
    rw [he]
  · intro w s
    change coeff w = s ↔ generic w = expansion s
    rw [← h w, cancel.eq_iff]

#print axioms tower1752Chart
end Q484.Curve
