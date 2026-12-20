import Q484.CrystalFull.TransportAvoidKernelAt
import Q484.Crystal.TraceGenericTranslate
namespace Q484.Crystal
open WeierstrassCurve.Affine
variable {O k K : Type*} [CommRing O] [Field k] [Field K]
    [DecidableEq K] [Infinite K] [IsAlgClosed K]
    {E : WeierstrassCurve K} [E.IsElliptic] [DecidableEq E.toAffine.FunctionField]
    {D : WeierstrassCurve k} [D.IsElliptic]
    [Algebra O E.toAffine.FunctionField]
    {R : Subalgebra O E.toAffine.FunctionField} {v : R →+* k}
    (ι : O →+* K) (ρ : O →+* k)
    (hc : ∀ c : O, TransportAt v (algebraMap K E.toAffine.FunctionField (ι c)) (ρ c))
set_option maxHeartbeats 1400000


theorem TransportAt.unique {M : Type*} [Field M] [Algebra O M] {S : Subalgebra O M}
    {w : S →+* k} {x : M} {i j : k} (h : TransportAt w x i) (g : TransportAt w x j) :
    i = j := by
  by_contra ne
  exact (h.sub g).ne (sub_ne_zero.mpr ne) (sub_self _)

theorem TransportAt.equation {M : Type*} [Field M] [Algebra O M] {S : Subalgebra O M}
    {w : S →+* k} {W : WeierstrassCurve M} {x y : M} {i j : k}
    (hx : TransportAt w x i) (hy : TransportAt w y j)
    (h₁ : TransportAt w W.a₁ D.a₁) (h₂ : TransportAt w W.a₂ D.a₂)
    (h₃ : TransportAt w W.a₃ D.a₃) (h₄ : TransportAt w W.a₄ D.a₄)
    (h₆ : TransportAt w W.a₆ D.a₆) (e : W.toAffine.Equation x y) : D.toAffine.Equation i j := by
  rw [WeierstrassCurve.Affine.equation_iff] at e ⊢
  have lhs := ((hy.pow 2).add ((h₁.mul hx).mul hy)).add (h₃.mul hy)
  have rhs := (((hx.pow 3).add (h₂.mul (hx.pow 2))).add (h₄.mul hx)).add h₆
  rw [e] at lhs
  exact lhs.unique rhs

include hc in
theorem transport_vertical_geometric (W : WeierstrassCurve O)
    (g : W.map ι = E) (r : W.map ρ = D)
    (X Y : R) (hx : X.val = traceGenericX E.toAffine) (hy : Y.val = traceGenericY E.toAffine) :
    ∃ P : D.toAffine.Point, P ≠ 0 ∧
      affineCoords D.toAffine P false = v X ∧ affineCoords D.toAffine P true = v Y := by
  have H := TransportAt.of_mem v X
  have G := TransportAt.of_mem v Y
  rw [hx] at H
  rw [hy] at G
  have eq : D.toAffine.Equation (v X) (v Y) := by
    refine TransportAt.equation H G ?_ ?_ ?_ ?_ ?_ (trace_generic_nonsingular E.toAffine).1
    · change TransportAt v (algebraMap K E.toAffine.FunctionField E.a₁) D.a₁
      rw [show E.a₁ = ι W.a₁ from congrArg WeierstrassCurve.a₁ g.symm,
        show D.a₁ = ρ W.a₁ from congrArg WeierstrassCurve.a₁ r.symm]
      exact hc _
    · change TransportAt v (algebraMap K E.toAffine.FunctionField E.a₂) D.a₂
      rw [show E.a₂ = ι W.a₂ from congrArg WeierstrassCurve.a₂ g.symm,
        show D.a₂ = ρ W.a₂ from congrArg WeierstrassCurve.a₂ r.symm]
      exact hc _
    · change TransportAt v (algebraMap K E.toAffine.FunctionField E.a₃) D.a₃
      rw [show E.a₃ = ι W.a₃ from congrArg WeierstrassCurve.a₃ g.symm,
        show D.a₃ = ρ W.a₃ from congrArg WeierstrassCurve.a₃ r.symm]
      exact hc _
    · change TransportAt v (algebraMap K E.toAffine.FunctionField E.a₄) D.a₄
      rw [show E.a₄ = ι W.a₄ from congrArg WeierstrassCurve.a₄ g.symm,
        show D.a₄ = ρ W.a₄ from congrArg WeierstrassCurve.a₄ r.symm]
      exact hc _
    · change TransportAt v (algebraMap K E.toAffine.FunctionField E.a₆) D.a₆
      rw [show E.a₆ = ι W.a₆ from congrArg WeierstrassCurve.a₆ g.symm,
        show D.a₆ = ρ W.a₆ from congrArg WeierstrassCurve.a₆ r.symm]
      exact hc _
  exact ⟨Point.some _ _ (D.toAffine.equation_iff_nonsingular.mp eq),Point.some_ne_zero _,rfl,rfl⟩
#print axioms transport_vertical_geometric
end Q484.Crystal
