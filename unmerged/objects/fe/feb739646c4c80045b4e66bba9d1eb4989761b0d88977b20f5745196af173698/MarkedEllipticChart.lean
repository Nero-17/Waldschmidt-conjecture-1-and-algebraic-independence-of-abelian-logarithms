import Q484.HeightComplex.MarkedChartLog
import Q484.HeightComplex.MarkedChartDeriv
import Q484.HeightComplex.MarkedChartAdd
namespace Q484.HeightFull.MarkedArchClassical
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local
open Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection Q484.Height
open scoped CategoryTheory.MonObj Classical
variable {L I : Type} [Field L] [NumberField L] [Algebra L ℂ] {A : AbelianVariety L}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} {c g₂ : L}
    (data : MarkedArchClassical E e s c g₂)
    {J : I → Type}
    (q : ∀ i, J i → ℂ)
    (hq : ∀ i j, data.S (q i j) ≠ 0)
    (hx : ∀ i j, data.X (q i j) ≠ 0)
    (hy : ∀ i j, data.Y (q i j) ≠ 0)
    (hζ : ∀ u, data.S u ≠ 0 → HasDerivAt data.ζ (-data.X u) u)

noncomputable def markedChart : EllipticChart J where
  X := data.X
  Y := data.Y
  ζ := data.ζ
  S := data.S
  g₂ := algebraMap L ℂ g₂
  q := q
  s := fun i j => -2 * data.X (q i j) / data.Y (q i j)
  hd := data.h.diff
  hs := fun i j => div_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) (hx i j)) (hy i j)
  hq := hq
  hlog := data.chartLog
  hX := data.chartX
  hY := data.chartY
  hζ := hζ
  hadd := fun u i j hu hs h => data.chartAdd u _ (hq i j) hu hs h

theorem markedChart_s :
    let D := data.markedChart q hq hx hy hζ
    ∀ i j, D.s i j = -2 * D.X (D.q i j) / D.Y (D.q i j) := fun _ _ => rfl
#print axioms markedChart
end Q484.HeightFull.MarkedArchClassical
