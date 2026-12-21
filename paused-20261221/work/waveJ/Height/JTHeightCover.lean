import JSHeightCover
import Mathlib.AlgebraicGeometry.Gluing
open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
namespace Q484.AddChange
noncomputable section
variable {K : Type} [Field K] {n : ℕ}
    {X Y : Scheme.{0}} (e d : X ⟶ space (Fin n) K)
def jointPivotOpen (p : Fin n × Fin n) : X.Opens :=
  (e ⁻¹ᵁ U K p.1) ⊓ (d ⁻¹ᵁ U K p.2)
theorem jointPivotTop : (⨆ p, jointPivotOpen e d p) = ⊤ := by
  apply top_unique
  intro x _
  have h (f : X ⟶ space (Fin n) K) :
      f x ∈ (⨆ i : Fin n, U K i) := by
    rw [Q484.Projection.ProjectiveChart.cover (Fin n) K]
    exact Set.mem_univ _
  obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp (h e)
  obtain ⟨b, hb⟩ := TopologicalSpace.Opens.mem_iSup.mp (h d)
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨(a,b), ha, hb⟩
def jointPivotCover : Scheme.OpenCover.{0} X :=
  X.openCoverOfIsOpenCover (jointPivotOpen e d) (jointPivotTop e d)
theorem jointPivotHomExt (f g : X ⟶ Y)
    (h : ∀ p, (jointPivotOpen e d p).ι ≫ f =
      (jointPivotOpen e d p).ι ≫ g) : f = g := by
  apply (jointPivotCover e d).hom_ext
  exact h
theorem jointPivotChange (inv : X ⟶ X) (s : X ⟶ Y)
    (transpose : Y ⟶ Y)
    (h : ∀ p, ((jointPivotOpen e (inv ≫ e) p).ι ≫ inv) ≫ s =
      ((jointPivotOpen e (inv ≫ e) p).ι ≫ s) ≫ transpose) :
    inv ≫ s = s ≫ transpose := by
  apply jointPivotHomExt e (inv ≫ e)
  intro p
  simpa only [Category.assoc] using h p
end
end Q484.AddChange
