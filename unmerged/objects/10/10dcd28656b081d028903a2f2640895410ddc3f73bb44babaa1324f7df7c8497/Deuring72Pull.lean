import Q484.CrystalFull.Deuring72PointRange
import Q484.CrystalFull.LiftValue

namespace Q484.CrystalFull
open Q484.Crystal Filter MvPolynomial WeierstrassCurve.Affine

variable {K : Type*} [Field K] [DecidableEq K] (E : WeierstrassCurve K)
    (L : Type*) [Field L] [Algebra K L] [DecidableEq L]
    (b : AddMonoid.End (E.map (algebraMap K L)).toAffine.Point) (i : Bool)

theorem deuring72_pull (P Q : MvPolynomial Bool L)
    (h : ∀ᶠ z in cofinite,
      eval (affineCoords (E.map (algebraMap K L)).toAffine z) Q ≠ 0 ∧
      eval (affineCoords _ z) P / eval (affineCoords _ z) Q = affineCoords _ (b z) i) :
    ∀ᶠ x in cofinite,
      eval (algebraMap K L ∘ affineCoords E.toAffine x) Q ≠ 0 ∧
      eval (algebraMap K L ∘ affineCoords E.toAffine x) P /
        eval (algebraMap K L ∘ affineCoords E.toAffine x) Q =
          affineCoords _ (b (traceKernelPointHom E L x)) i := by
  have inj : Function.Injective (traceKernelPointHom E L) :=
    Point.map_injective (W' := E.toAffine) (Algebra.ofId K L)
  filter_upwards [inj.tendsto_cofinite.eventually h] with x hx
  have e : affineCoords (E.map (algebraMap K L)).toAffine (traceKernelPointHom E L x) =
      algebraMap K L ∘ affineCoords E.toAffine x :=
    funext (deuring72_point_coords E L x)
  rw [e] at hx
  exact hx

theorem deuring72_pull_map (P Q : MvPolynomial Bool K)
    (h : ∀ᶠ z in cofinite,
      eval (affineCoords (E.map (algebraMap K L)).toAffine z) (MvPolynomial.map (algebraMap K L) Q) ≠ 0 ∧
      eval (affineCoords _ z) (MvPolynomial.map (algebraMap K L) P) /
        eval (affineCoords _ z) (MvPolynomial.map (algebraMap K L) Q) = affineCoords _ (b z) i) :
    ∀ᶠ x in cofinite, eval (affineCoords E.toAffine x) Q ≠ 0 ∧
      algebraMap K L (eval (affineCoords E.toAffine x) P / eval (affineCoords E.toAffine x) Q) =
        affineCoords _ (b (traceKernelPointHom E L x)) i := by
  filter_upwards [deuring72_pull E L b i _ _ h] with x hx
  rw [lift_eval_map, lift_eval_map] at hx
  exact ⟨fun hz => hx.1 (by rw [hz,map_zero]), by rw [map_div₀]; exact hx.2⟩

end Q484.CrystalFull
