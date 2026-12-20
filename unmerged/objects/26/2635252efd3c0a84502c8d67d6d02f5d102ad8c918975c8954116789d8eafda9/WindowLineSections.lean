import Q484.HeightFull.ActionMilneModel
import Q484.HeightFull.GoodLineZero
import Q484.Geometry.TorsorLocal
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height Q484.Geometry Q484.HeightFull
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {K : Type} [Field K] {B T : Over (Spec (.of K))}

theorem windowLineSections (π : T ⟶ B) {E : Over B.left}
    {zero : B.left ⟶ E.left} (i : Over.mk π.left ⟶ E) [IsOpenImmersion i.left]
    (complement : Set.range i.left = (Set.range zero)ᶜ)
    (charts : ∀ y : B.left, ∃ U : B.left.Opens, y ∈ U ∧ LineChart E zero U)
    (a : B.left) : ∃ V : B.left.Opens, a ∈ V ∧
      ∃ s : openSource B V ⟶ T, s ≫ π = openArrow B V := by
  obtain ⟨V,ha,h⟩ := charts a
  obtain ⟨s,hs⟩ := h.punctured_section (lineChart_zero_section charts) i complement
  change s ≫ π.left = V.ι at hs
  have hw : s ≫ T.hom = V.ι ≫ B.hom := by rw [← Over.w π, ← Category.assoc, hs]
  exact ⟨V, ha, Over.homMk s hw, Over.OverMorphism.ext hs⟩

variable [Algebra K ℂ] {C : AbelianVariety K} [GrpObj T] [IsCommMonObj T]
  [GrpObj (Q484.Mixed.schemeTorus K Unit)]
open Q484.Projection.ProjectiveChart
theorem windowMilneSections {π : T ⟶ C.variety} [IsMonHom π]
    {e : C.variety.left ⟶ space (Fin 3) K}
    {r : schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))}
    (m : ActionMilneModel π e r) (a : C.variety.left) :
    ∃ V : C.variety.left.Opens, a ∈ V ∧
      ∃ s : openSource C.variety V ⟶ T, s ≫ π = openArrow C.variety V := by
  letI := m.inst3
  exact windowLineSections π m.i m.complement m.charts a

#print axioms windowMilneSections
end Q484.JointCrystal
