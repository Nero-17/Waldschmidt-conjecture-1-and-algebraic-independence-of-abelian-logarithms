import Q484.CrystalFull.Deuring72PointRange
import Q484.CrystalFull.Deuring72Subgroup
import Q484.Crystal.TraceGeometricLaws
import Q484.Crystal.TraceKernelFaithful
import Q484.Crystal.InfPoints

namespace Q484.CrystalFull
open Q484.Crystal Filter MvPolynomial

theorem deuring72_coord_descent {K : Type*} [Field K] [DecidableEq K]
    [IsAlgClosed K] [CharZero K] (E : WeierstrassCurve K) [E.IsElliptic]
    (L : Type*) [Field L] [Algebra K L] [DecidableEq L]
    (b : AddMonoid.End (E.map (algebraMap K L)).toAffine.Point)
    (h : ∀ i : Bool, ∃ P Q : MvPolynomial Bool K, ∀ᶠ x in cofinite,
      eval (affineCoords E.toAffine x) Q ≠ 0 ∧
      algebraMap K L (eval (affineCoords E.toAffine x) P /
        eval (affineCoords E.toAffine x) Q) =
          affineCoords _ (b (traceKernelPointHom E L x)) i) :
    ∃ β : AddMonoid.End E.toAffine.Point, TraceRationalMap β ∧
      ∀ x, traceKernelPointHom E L (β x) = b (traceKernelPointHom E L x) := by
  haveI : Infinite E.toAffine.Point := infinite_affine_points E.toAffine
  choose P Q hPQ using h
  have both : ∀ᶠ x in cofinite, ∀ i : Bool,
      eval (affineCoords E.toAffine x) (Q i) ≠ 0 ∧
      algebraMap K L (eval (affineCoords E.toAffine x) (P i) /
        eval (affineCoords E.toAffine x) (Q i)) =
          affineCoords _ (b (traceKernelPointHom E L x)) i := by
    filter_upwards [hPQ false, hPQ true] with x hx hy
    rintro (_ | _)
    · exact hx
    · exact hy
  have inj : Function.Injective (traceKernelPointHom E L) := by
    intro x y e
    rw [traceKernelPointHom_apply, traceKernelPointHom_apply] at e
    exact trace_kernel_point_injective E L e
  have hr : ∀ᶠ x in cofinite, ∃ y,
      traceKernelPointHom E L y = b (traceKernelPointHom E L x) := by
    filter_upwards [both] with x hx
    apply deuring72_point_range E L
    intro i
    exact ⟨_, (hx i).2⟩
  obtain ⟨β, hβ⟩ := deuring72_subgroup (traceKernelPointHom E L) inj b hr
  refine ⟨β, ⟨P, Q, ?_⟩, hβ⟩
  filter_upwards [both] with x hx
  intro i
  refine ⟨(hx i).1, ?_⟩
  apply (algebraMap K L).injective
  rw [(hx i).2, ← hβ x]
  exact deuring72_point_coords E L (β x) i

end Q484.CrystalFull
