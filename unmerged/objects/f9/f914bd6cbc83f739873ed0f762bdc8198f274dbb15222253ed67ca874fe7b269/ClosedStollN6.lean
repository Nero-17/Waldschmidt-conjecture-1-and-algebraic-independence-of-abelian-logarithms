import Q484.AddGraph.ChartGen
import Q484.Curve.StollVeryAmple
import Q484.Curve.ProjectiveCoordinates
import Q484.TenBridge.Surface

namespace Q484.Unnumbered
open CategoryTheory AlgebraicGeometry MvPolynomial Q484.Geometry Q484.Curve Q484.Rank
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
attribute [local instance] sectionAlgebra MvPolynomial.weightedGradedAlgebra
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 1500000

private theorem full_adjoin {K R I : Type} [Field K] [CommRing R] [Algebra K R]
    (v : I → R) (h : Function.Surjective (aeval (R := K) v)) :
    Algebra.adjoin K (Set.range v) = ⊤ := by
  apply top_unique
  intro a ha
  obtain ⟨p,rfl⟩ := h a
  clear ha
  induction p using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact Subalgebra.algebraMap_mem _ _
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))

theorem closed_stoll (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    (e : (powerBaseObject E).variety.left ⟶ space (Fin 3) Ω) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) Ω = (powerBaseObject E).variety.hom)
    (mem : ∀ (x : (powerBaseObject E).points) (i : Fin 3),
      pointSupport (powerBaseObject E).variety x.toMul ∈ e ⁻¹ᵁ U Ω i ↔
        (c.rep Ω ((extendedPoints E).symm x)).val i ≠ 0)
    (val : ∀ (x : (powerBaseObject E).points) (i : Fin 3)
      (hx : pointSupport (powerBaseObject E).variety x.toMul ∈ e ⁻¹ᵁ U Ω i) (j : Fin 3),
      let P := c.rep Ω ((extendedPoints E).symm x)
      sectionValue (e ⁻¹ᵁ U Ω i) (e.app (U Ω i) (sectionEquiv Ω i (ratio Ω i j)))
        x.toMul.left hx = P.val j / P.val i) :
    stollProjectiveEmbedding (powerBaseObject E)
      (fun x => (c.rep Ω ((extendedPoints E).symm x)).val) := by
  refine ⟨fun x => (c.rep Ω ((extendedPoints E).symm x)).property.1, ?_,
    (fun i => e ⁻¹ᵁ U Ω i), ?_, ?_⟩
  · intro y z a h
    have ha : a ≠ 0 := by
      intro hz
      exact (c.rep Ω ((extendedPoints E).symm z)).property.1 (by simpa [hz] using h)
    symm
    apply (extendedPoints E).symm.injective
    apply c.separate Ω
    exact ⟨Units.mk0 a ha, h.symm⟩
  · apply top_unique
    intro x _
    have hx : e x ∈ ⨆ i : Fin 3, U Ω i := by rw [cover]; trivial
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i,hi⟩
  · intro i
    exact ⟨(affine_U Ω i).preimage e, fun y => mem y i,
      fun j => e.app (U Ω i) (sectionEquiv Ω i (ratio Ω i j)),
      full_adjoin _ (Q484.AddGraph.chartGen _ e he i), fun y hy j => val y i hy j⟩

#print axioms closed_stoll
end Q484.Unnumbered
