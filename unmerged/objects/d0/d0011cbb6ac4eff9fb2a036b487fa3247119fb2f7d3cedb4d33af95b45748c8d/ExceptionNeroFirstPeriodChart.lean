import Q484.Crystal.ExceptionNeroFirstPeriodTower
import Q484.HeightFull.MarkedArchClassical

namespace Q484.Crystal.NeroFirstCopy
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightFull Q484.HeightGrid Q484.Height.MarkedProjectionData
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

variable {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    {C : AbelianVariety L} {E : VectorExtension C}
    {e : C.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject C e i ⟶ E.total} {c g₂ : L}
    (data : MarkedArchClassical E e s c g₂)

theorem firstPeriodChart {C' : AbelianVariety L} {E' : VectorExtension C'}
    {e' : C'.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e']
    {s' : ∀ i, standardObject C' e' i ⟶ E'.total} {c' g₂' : L}
    (other : MarkedArchClassical E' e' s' c' g₂')
    (f : E.ambientPoints ℂ →+ E'.ambientPoints ℂ)
    (α β δ : ℂ) (ha : α ≠ 0)
    (chart : ∀ z, data.projC z ≠ 0 → other.projC (α*z) ≠ 0 →
      f (vectorLocalAtZero E e s (data.projC z)) =
        vectorLocalAtZero E' e' s' (other.projC (α*z)) +
          vectorPairMap E' (algebraMap L ℂ) (fun _ => c')
            (β*z + δ*data.ζ z - other.ζ (α*z)))
    (vert : ∀ t, f (vectorPairMap E (algebraMap L ℂ) (fun _ => c) t) =
      vectorPairMap E' (algebraMap L ℂ) (fun _ => c') (δ*t)) :
    ∀ z w, other.expV (α*z,β*z + δ*w) = f (data.expV (z,w)) := by
  let bad := Set.range data.Λ ∪ Set.range (fun v => other.Λ v / α)
  have hb : bad.Countable := (Set.countable_range _).union (Set.countable_range _)
  have good (z w : ℂ) (hz : z ∉ bad) :
      other.expV (α*z,β*z + δ*w) = f (data.expV (z,w)) := by
    have h₁ : data.projC z ≠ 0 := fun h => hz (Or.inl ((data.exactness z).mp h))
    have h₂ : other.projC (α*z) ≠ 0 := by
      intro h
      obtain ⟨v,hv⟩ := (other.exactness _).mp h
      exact hz (Or.inr ⟨v,(div_eq_iff ha).mpr (hv.trans (mul_comm _ _))⟩)
    have h₃ := data.ch z (w - data.ζ z) h₁
    have h₄ := other.ch (α*z) (β*z + δ*w - other.ζ (α*z)) h₂
    rw [sub_add_cancel] at h₃ h₄
    rw [h₃,h₄,map_add,chart z h₁ h₂,vert,add_assoc,← map_add]
    congr 2
    ring
  intro z w
  have hc := hb.union (hb.image (fun u => u - z))
  obtain ⟨y,hy⟩ : ∃ y, y ∉ bad ∪ (fun u => u - z) '' bad := by
    letI : Uncountable ℂ := Complex.ofReal_injective.uncountable
    by_contra! h
    have hcount : (Set.univ : Set ℂ).Countable := hc.mono (fun y _ => h y)
    exact (Set.not_countable_univ : ¬ (Set.univ : Set ℂ).Countable) hcount
  have h₁ : y ∉ bad := fun h => hy (Or.inl h)
  have h₂ : z + y ∉ bad := fun h => hy (Or.inr ⟨z+y,h,by abel⟩)
  have he := good (z+y) (w+0) h₂
  rw [show (α*(z+y),β*(z+y)+δ*(w+0)) = (α*z,β*z+δ*w) + (α*y,β*y+δ*0) by
        ext <;> simp <;> ring,
      show (z+y,w+(0:ℂ)) = (z,w) + (y,(0:ℂ)) by rfl,
      map_add,map_add,map_add,good y 0 h₁] at he
  exact add_right_cancel he

end Q484.Crystal.NeroFirstCopy
