import Q484.Crystal.ExceptionNeroFirstVeluTraceConstant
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

variable {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    {C : AbelianVariety L} {E : VectorExtension C}
    {e : C.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject C e i ⟶ E.total} {c g₂ : L}
    (other : MarkedArchClassical E e s c g₂)

open Filter Topology

theorem firstVeluTraceRegular (a : ℂ) (ha : a ≠ 0) (f : ℂ → ℂ)
    (hd : ∀ z, other.projC (a * z) ≠ 0 → HasDerivAt f 0 z)
    (lim : Tendsto f (𝓝[≠] 0) (𝓝 0)) :
    ∀ z, other.projC (a * z) ≠ 0 → f z = 0 := by
  let S := {z : ℂ | other.projC (a * z) = 0}
  have count : S.Countable := by
    apply (Set.countable_range (fun v => other.Λ v / a)).mono
    intro z hz
    obtain ⟨v,hv⟩ := (other.exactness (a * z)).mp hz
    exact ⟨v,(div_eq_iff ha).mpr (hv.trans (mul_comm _ _))⟩
  have cont : Continuous (fun z : ℂ => a * z) := continuous_const.mul continuous_id
  have closed : IsClosed S := by
    have eq : S = {z : ℂ | other.S (a * z) = 0} := by
      ext z
      exact (other.hz _).symm
    rw [eq]
    exact isClosed_eq (other.h.diff.continuous.comp cont) continuous_const
  apply firstVeluTraceConstant S count closed f hd _ lim
  have hs : Tendsto (fun z => other.S z / z) (𝓝[≠] 0) (𝓝 1) := by
    apply (hasDerivAt_iff_tendsto_slope.mp other.disc.one).congr'
    exact Eventually.of_forall fun z => by simp [slope_def_field,other.disc.zero]
  have nz : ∀ᶠ z in 𝓝[≠] (0 : ℂ), other.S z ≠ 0 := by
    filter_upwards [hs.eventually_ne one_ne_zero] with z hz
    exact fun h => hz (by simp [h])
  have ht : Tendsto (fun z : ℂ => a * z) (𝓝 0) (𝓝 0) := by
    simpa using cont.tendsto 0
  have near : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → other.S z ≠ 0 :=
    eventually_nhdsWithin_iff.mp nz
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [ht.eventually near] with z hz
  exact fun hn h => hz (mul_ne_zero ha hn) ((other.hz _).mpr h)

#print axioms firstVeluTraceRegular
end Q484.Crystal.NeroFirstCopy
