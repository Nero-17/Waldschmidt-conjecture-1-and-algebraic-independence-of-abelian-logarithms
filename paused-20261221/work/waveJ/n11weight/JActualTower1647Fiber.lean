import JActualTower1610Chart
namespace Q484.Curve.Tower1610
open Module
variable {K U W ρ : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup W] [Module K W]

noncomputable def fixedFiber (x : ρ → U) (g : U →ₗ[K] W) :
    {f : U →ₗ[K] W // ∀ i, f (x i) = g (x i)} ≃
      ((U ⧸ Submodule.span K (Set.range x)) →ₗ[K] W) := by
  let S := Submodule.span K (Set.range x)
  have hk (f : {f : U →ₗ[K] W // ∀ i, f (x i) = g (x i)}) :
      S ≤ LinearMap.ker (f.val - g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (f.property i) :
      f.val (x i) - g (x i) = 0)
  refine { toFun := fun f => S.liftQ (f.val - g) (hk f)
           invFun := fun d => ⟨d.comp S.mkQ + g, ?_⟩
           left_inv := ?_
           right_inv := ?_ }
  · intro i
    change d (S.mkQ (x i)) + g (x i) = g (x i)
    have hz : S.mkQ (x i) = 0 :=
      (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span ⟨i,rfl⟩)
    rw [hz,map_zero,zero_add]
  · intro f
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    exact sub_add_cancel (f.val u) (g u)
  · intro d
    apply LinearMap.ext
    intro y
    obtain ⟨u,rfl⟩ := S.mkQ_surjective y
    exact add_sub_cancel_right (d (S.mkQ u)) (g u)

theorem fixedDirections [FiniteDimensional K U] [FiniteDimensional K W] (x : ρ → U) :
    finrank K (LinearMap.ker (restrictRows (W := W) (Submodule.span K (Set.range x)))) =
      (finrank K U - finrank K (Submodule.span K (Set.range x))) * finrank K W :=
  directionDimension _

#print axioms fixedFiber
#print axioms fixedDirections
end Q484.Curve.Tower1610
