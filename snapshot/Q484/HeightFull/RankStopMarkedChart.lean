import Q484.HeightFull.MarkedUnitMapPoint
import Q484.HeightComplex.MarkedEllipticChart
import Q484.HeightFull.ChosenWindowPsiLabels
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightGrid Q484.Crystal Q484.Height.ComplexFactor
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
variable {L I : Type} [Field L] [NumberField L] [Algebra L ℂ] [Fintype I] [LinearOrder I]
theorem rankStopMarkedChart {A : AbelianVariety L} {E : VectorExtension A}
    {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {sec : ∀ i, standardObject A e i ⟶ E.total} {c g₂ g₃ : L}
    [(markedShort g₂ g₃).IsElliptic]
    (data : MarkedArchClassical E e sec c g₂)
    (proj : ℂ →+ (markedShort (algebraMap L ℂ g₂) (algebraMap L ℂ g₃)).Point)
    (lg : (markedShort g₂ g₃).Point → ℂ)
    (points : I → (markedShort g₂ g₃).Point)
    (affine : ∀ z, data.S z ≠ 0 → ∃ h, proj z = .some (data.X z) (data.Y z/2) h)
    (zeros : ∀ z, data.S z = 0 ↔ proj z = 0)
    (law : ∀ a, proj (lg a) = markedMapPoint (algebraMap L ℂ) g₂ g₃ a)
    (nx : ∀ i, markedX (points i) ≠ 0) (ny : ∀ i, markedY (points i) ≠ 0)
    (hζ : ∀ u, data.S u ≠ 0 → HasDerivAt data.ζ (-data.X u) u) :
    ∃ chart : EllipticChart (Labels (upperMarks (I:=I))),
      chart.S = data.S ∧ chart.X = data.X ∧ chart.Y = data.Y ∧ chart.ζ = data.ζ ∧
      chart.g₂ = algebraMap L ℂ g₂ ∧
      (∀ i (j : upperMarks i), chart.q (.inl i) j = lg (points j.val)) ∧
      ∀ i (j : upperMarks i), algebraMap L ℂ (markedY (points j.val)) = chart.Y (chart.q (.inl i) j) := by
  have nzX (i : I) : markedX (proj (lg (points i))) ≠ 0 := by
    rw [law,markedMapPoint_X]
    exact (map_ne_zero _).mpr (nx i)
  have nzY (i : I) : markedY (proj (lg (points i))) ≠ 0 := by
    rw [law,markedMapPoint_Y]
    exact (map_ne_zero _).mpr (ny i)
  have hs (i : I) : data.S (lg (points i)) ≠ 0 := by
    intro h
    apply nzX i
    rw [(zeros _).mp h]
    rfl
  have hx (i : I) : data.X (lg (points i)) ≠ 0 := by
    obtain ⟨h,eq⟩ := affine _ (hs i)
    have hz := nzX i
    rw [eq] at hz
    exact hz
  have hy (i : I) : data.Y (lg (points i)) ≠ 0 := by
    obtain ⟨h,eq⟩ := affine _ (hs i)
    have hz := nzY i
    rw [eq] at hz
    change 2 * (data.Y (lg (points i)) / 2) ≠ 0 at hz
    exact fun h => hz (by rw [h,zero_div,mul_zero])
  let col : ∀ i, Labels (upperMarks (I:=I)) i → I := fun i =>
    match i with
    | .inl _ => fun j => j.val
    | .inr _ => fun j => Empty.elim j
  have eqY (i : I) : algebraMap L ℂ (markedY (points i)) = data.Y (lg (points i)) := by
    obtain ⟨h,eq⟩ := affine _ (hs i)
    rw [← markedMapPoint_Y,← law,eq]
    change 2 * (data.Y (lg (points i)) / 2) = _
    ring
  exact ⟨data.markedChart (fun i j => lg (points (col i j))) (fun i j => hs (col i j))
    (fun i j => hx (col i j)) (fun i j => hy (col i j)) hζ,rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl,fun _ j => eqY j.val⟩
#print axioms rankStopMarkedChart
end Q484.HeightFull
