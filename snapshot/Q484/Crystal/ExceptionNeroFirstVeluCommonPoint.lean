import Q484.Crystal.ExceptionNeroFirstPeriodTower

namespace Q484.Crystal.NeroFirstCopy
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightFull Q484.HeightGrid Q484.Height.MarkedProjectionData
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

theorem firstVeluCommonPoint {L I : Type} [Field L] [NumberField L] [Algebra L ℂ]
    [Countable I]
    {C : AbelianVariety L} {E : VectorExtension C}
    {e : C.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject C e i ⟶ E.total} {c g₂ : L}
    (data : MarkedArchClassical E e s c g₂)
    {C' : I → AbelianVariety L} {E' : ∀ i, VectorExtension (C' i)}
    {e' : ∀ i, (C' i).variety.left ⟶ space (Fin 3) L} [∀ i, IsClosedImmersion (e' i)]
    {s' : ∀ i j, standardObject (C' i) (e' i) j ⟶ (E' i).total} {c' g₂' : I → L}
    (other : ∀ i, MarkedArchClassical (E' i) (e' i) (s' i) (c' i) (g₂' i))
    (base : ∀ i, C.pointsOver ℂ →+ (C' i).pointsOver ℂ)
    (a : I → ℂ) (ha : ∀ i, a i ≠ 0)
    (compat : ∀ i z, base i (data.projC z) = (other i).projC (a i * z)) :
    ∃ q : ℂ, ∀ i, base i (data.projC q) ≠ 0 := by
  let bad (p : I × (ℤ × ℤ)) := (other p.1).Λ p.2 / a p.1
  obtain ⟨q,hq⟩ : ∃ q : ℂ, q ∉ Set.range bad := by
    by_contra! h
    apply Set.not_countable_univ (α := ℝ)
    exact ((Set.countable_range bad).preimage Complex.ofReal_injective).mono
      (fun x _ => h (x : ℂ))
  refine ⟨q,?_⟩
  intro i h
  rw [compat] at h
  obtain ⟨v,hv⟩ := ((other i).exactness _).mp h
  apply hq
  refine ⟨(i,v),?_⟩
  change (other i).Λ v / a i = q
  exact (div_eq_iff (ha i)).mpr (hv.trans (mul_comm _ _))

#print axioms firstVeluCommonPoint
end Q484.Crystal.NeroFirstCopy
