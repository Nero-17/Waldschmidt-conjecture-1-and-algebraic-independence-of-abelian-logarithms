import JActualTower1602Fiber
namespace Q484.Curve.Tower1610
variable {K U W : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup W] [Module K W]

noncomputable def restrictRows (S : Submodule K U) :
    (U →ₗ[K] W) →ₗ[K] (S →ₗ[K] W) where
  toFun f := f.comp S.subtype
  map_add' := by intro f g; rfl
  map_smul' := by intro a f; rfl

noncomputable def quotientDirection (S : Submodule K U) :
    LinearMap.ker (restrictRows (W := W) S) ≃ₗ[K] ((U ⧸ S) →ₗ[K] W) where
  toFun f := S.liftQ f.val (by
    intro x hx
    apply LinearMap.mem_ker.mpr
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp f.property) ⟨x,hx⟩)
  invFun g := ⟨g.comp S.mkQ, by
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro x
    change g (S.mkQ x.val) = 0
    rw [show S.mkQ x.val = 0 from
      (Submodule.Quotient.mk_eq_zero S).mpr x.property, map_zero]⟩
  left_inv := by
    intro f
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    rfl
  right_inv := by
    intro g
    apply LinearMap.ext
    intro x
    obtain ⟨u,rfl⟩ := S.mkQ_surjective x
    rfl
  map_add' := by
    intro f g
    apply LinearMap.ext
    intro x
    obtain ⟨u,rfl⟩ := S.mkQ_surjective x
    rfl
  map_smul' := by
    intro a f
    apply LinearMap.ext
    intro x
    obtain ⟨u,rfl⟩ := S.mkQ_surjective x
    rfl

theorem directionDimension [FiniteDimensional K U] [FiniteDimensional K W]
    (S : Submodule K U) :
    Module.finrank K (LinearMap.ker (restrictRows (W := W) S)) =
      (Module.finrank K U - Module.finrank K S) * Module.finrank K W := by
  rw [(quotientDirection (W := W) S).finrank_eq, Module.finrank_linearMap]
  have hs := S.finrank_quotient_add_finrank
  rw [show Module.finrank K (U ⧸ S) = Module.finrank K U - Module.finrank K S by omega]

variable {r d : ℕ}
def graphRows (A : Matrix (Fin r) (Fin d) K) :
    Matrix (Fin r) (Fin r ⊕ Fin d) K :=
  Matrix.of fun i j => Sum.elim (fun k => if i = k then 1 else 0) (A i) j

theorem graphIndependent (A : Matrix (Fin r) (Fin d) K) :
    LinearIndependent K (fun i => graphRows A i) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc k
  have h := congrFun hc (Sum.inl k)
  simpa [Finset.sum_apply, graphRows] using h

theorem normalizedChart :
    Function.Surjective
      (fun M : {M : Matrix (Fin r) (Fin r ⊕ Fin d) K //
        LinearIndependent K (fun i => M i) ∧
        ∀ i k, M i (Sum.inl k) = if i = k then 1 else 0} =>
        Matrix.of fun (i : Fin r) (j : Fin d) => M.val i (Sum.inr j)) := by
  intro A
  exact ⟨⟨graphRows A, graphIndependent A, fun _ _ => rfl⟩, rfl⟩

#print axioms directionDimension
#print axioms normalizedChart
end Q484.Curve.Tower1610
