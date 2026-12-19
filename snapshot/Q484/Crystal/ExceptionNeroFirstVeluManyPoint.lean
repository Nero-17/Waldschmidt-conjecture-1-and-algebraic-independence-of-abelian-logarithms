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

theorem firstVeluManyPoint {F I : Type} [Field F] [NumberField F] [Algebra F ℂ]
    [Countable I] {base : I ⊕ (I × Fin 4) → AbelianVariety F}
    {extn : ∀ r, VectorExtension (base r)}
    {emb : ∀ r, (base r).variety.left ⟶ space (Fin 3) F} [∀ r, IsClosedImmersion (emb r)]
    {s : ∀ r i, standardObject (base r) (emb r) i ⟶ (extn r).total}
    {c g₂ : I ⊕ (I × Fin 4) → F}
    (data : ∀ r, MarkedArchClassical (extn r) (emb r) (s r) (c r) (g₂ r))
    (b : ∀ l : I × Fin 4, (base (.inl l.1)).pointsOver ℂ →+ (base (.inr l)).pointsOver ℂ)
    (a : I × Fin 4 → ℂ) (ha : ∀ l, a l ≠ 0)
    (compat : ∀ l z, b l ((data (.inl l.1)).projC z) = (data (.inr l)).projC (a l * z)) :
    ∃ q : ℂ, ∀ l : I × Fin 4, b l ((data (.inl l.1)).projC q) ≠ 0 := by
  let bad (p : (I × Fin 4) × (ℤ × ℤ)) := (data (.inr p.1)).Λ p.2 / a p.1
  obtain ⟨q,hq⟩ : ∃ q : ℂ, q ∉ Set.range bad := by
    by_contra! h
    apply Set.not_countable_univ (α := ℝ)
    exact ((Set.countable_range bad).preimage Complex.ofReal_injective).mono
      (fun x _ => h (x : ℂ))
  refine ⟨q,?_⟩
  intro l h
  rw [compat] at h
  obtain ⟨v,hv⟩ := ((data (.inr l)).exactness _).mp h
  apply hq
  refine ⟨(l,v),?_⟩
  change (data (.inr l)).Λ v / a l = q
  exact (div_eq_iff (ha l)).mpr (hv.trans (mul_comm _ _))

#print axioms firstVeluManyPoint
end Q484.Crystal.NeroFirstCopy
