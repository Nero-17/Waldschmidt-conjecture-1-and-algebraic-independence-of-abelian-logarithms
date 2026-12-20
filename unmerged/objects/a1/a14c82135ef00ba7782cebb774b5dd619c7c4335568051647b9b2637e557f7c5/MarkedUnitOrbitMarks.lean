import Q484.HeightFull.MarkedProjectionData
import Q484.HeightFull.MarkedDeletion
import Q484.HeightFull.MarkedUnitMapPoint

namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull
open scoped CategoryTheory.MonObj Classical

theorem MarkedProjection.marks_hom {I E U : Type} [AddCommGroup E] [AddCommGroup U]
    {J : I → Type} (φ : E →+ U) (P : ∀ i, J i → E) (i) (k : Labels J i) :
    φ (marks P i k) = marks (fun i k => φ (P i k)) i k := by
  cases i with
  | inl i => rfl
  | inr i => exact Empty.elim k

namespace MarkedProjectionData
variable {L F I : Type} [Field L] [Field F] [Algebra L F] {J : I → Type}
  {G B : Over (Spec (.of L))} [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]

local notation "Tgt" => schemePoints B (Over.mk (fieldSpecMap L F))

theorem orbit_marks (D : MarkedProjectionData G B F J) {U V : Type}
    [AddCommGroup U] [AddCommGroup V] (φ₀ : schemePoints B (Over.mk (𝟙 (Spec (.of L)))) →+ U) (φ : Tgt →+ V) (j : U →+ V)
    (comm : ∀ x, φ (restrictPoints B (fieldPointArrow L F) x) = j (φ₀ x))
    (i) (k : Labels J i) :
    φ (MarkedProjection.marks D.marks i k) =
      j (MarkedProjection.marks (fun i k => φ₀ (D.mark i k)) i k) := by
  cases i with
  | inl i => exact comm (D.mark i k)
  | inr i => exact Empty.elim k

theorem orbit_marks_sigma (D : MarkedProjectionData G B F J) {g₂ g₃ : L}
    (φ₀ : schemePoints B (Over.mk (𝟙 (Spec (.of L)))) →+ (markedShort g₂ g₃).Point)
    (φ : Tgt →+ (markedShort (algebraMap L F g₂) (algebraMap L F g₃)).Point)
    (comm : ∀ x, φ (restrictPoints B (fieldPointArrow L F) x) =
      markedMapPoint (algebraMap L F) g₂ g₃ (φ₀ x)) (i) (k : Labels J i) :
    MarkedProjection.marks (fun i k => φ (D.marks i k)) i k =
      markedMapPoint (algebraMap L F) g₂ g₃
        (MarkedProjection.marks (fun i k => φ₀ (D.mark i k)) i k) := by
  rw [← MarkedProjection.marks_hom φ D.marks]
  exact D.orbit_marks φ₀ φ _ comm i k

#print axioms orbit_marks_sigma
end MarkedProjectionData
end Q484.Height

