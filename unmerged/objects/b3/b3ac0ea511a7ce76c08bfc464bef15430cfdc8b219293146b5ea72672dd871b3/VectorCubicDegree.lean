import Q484.HeightFull.VectorCubicDegreeUpper
import Q484.HeightFull.VectorCubicDegreePositive
import Q484.HeightFull.VectorCubicValue
import Q484.HeightFull.VectorPlaneCover
import Q484.HeightFull.VectorPlaneEquation
import Q484.Geometry.Bost
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Projection.ProjectiveChart
open Q484.AddChange Q484.Main Q484.AddGraph Q484.Geometry.VectorExtension
open scoped CategoryTheory.MonObj
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (a b : K) (image : Set.range e = ↑(vectorCubicSet a b))
include he image in
theorem vectorCubicPlaneCover : (e ⁻¹ᵁ U K 2) ⊔ (e ⁻¹ᵁ U K 1) = ⊤ := by
  apply top_unique
  apply vectorOpenComplexLE A
  intro y _
  by_cases hz : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2
  · exact Or.inl hz
  right
  obtain ⟨x,h⟩ := normalized_exists (y.toMul.left ≫ e)
  obtain ⟨i,hi⟩ := h.unit
  have hm := (h.mem i).mp (hi.trans_ne one_ne_zero)
  fin_cases i
  · have hv := vectorCubicValue (A:=A) (F:=ℂ) e he a b image y 0 hm
    have hz' : pivotRatios e 0 y hm 2 = 0 :=
      not_ne_iff.mp (fun hn => hz ((vectorPlanePivotMem e y 0 hm 2).mp hn))
    have hd : pivotRatios e 0 y hm 0 = 1 := by
      unfold pivotRatios
      rw [ratio_diag,map_one,map_one,map_one]
    simp [vectorCubicForm,hz',hd] at hv
  · exact hm
  · exact (hz hm).elim

include he image in
theorem vectorCubicDegreeBound (E : VectorExtension A) (hu : E.universal) :
    E.degree ≤ 1 := by
  let O := e ⁻¹ᵁ U K 1
  letI : Algebra K Γ(O.toScheme,⊤) := vectorOpenAlgebra (vectorOpen A O)
  let s := -O.topIso.inv (hyperplaneEq e 1 0)
  let w := -O.topIso.inv (hyperplaneEq e 1 2)
  let h := 1 - algebraMap K Γ(O.toScheme,⊤) a * s * w - algebraMap K Γ(O.toScheme,⊤) b * w^2
  refine vectorCubicDegreeUpper E hu e (O.ι ''ᵁ O.toScheme.basicOpen h)
    (vectorCubicPlaneCover e he a b image) he a b rfl ?_
  apply vectorPlaneEquation e he a b
  intro y hy
  have hv := vectorCubicValue (A:=A) (F:=ℂ) e he a b image y 1 hy
  have hd : pivotRatios e 1 y hy 1 = 1 := by
    unfold pivotRatios
    rw [ratio_diag,map_one,map_one,map_one]
  simp only [vectorCubicForm,map_sub,map_mul,map_pow,MvPolynomial.aeval_X,MvPolynomial.aeval_C,hd] at hv
  dsimp only
  linear_combination -hv

include he image in
theorem vectorCubicDegreeOfNonsplit (classification : BostClassification A)
    (F : VectorExtension A)
    (ns : ∀ s : A.variety ⟶ F.total, IsMonHom s → s ≫ F.projection ≠ 𝟙 A.variety) :
    ∃ E : VectorExtension A, E.universal ∧ E.degree = 1 := by
  obtain ⟨E,hu⟩ := exists_universal_of_classification classification
  exact ⟨E,hu,le_antisymm (vectorCubicDegreeBound e he a b image E hu)
    (vectorCubicDegreePositive E hu F ns)⟩
#print axioms vectorCubicDegreeOfNonsplit
end Q484.HeightFull


