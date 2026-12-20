import Q484.Crystal.TracePeriodPair
import Q484.Crystal.TracePeriodPrimitive
namespace Q484.JointCrystal
open Q484.Crystal
open scoped PeriodPair

theorem entry75PeriodZeta {G : Type*} [AddCommGroup G]
    (exp : ℂ →+ G) (Λ : ℤ × ℤ →+ ℂ)
    (exactness : ∀ z, exp z = 0 ↔ ∃ x, Λ x = z)
    (L : PeriodPair) (periods : Set.range Λ = (L.lattice : Set ℂ)) :
    ∃ quasi : ℤ × ℤ →+ ℂ,
      IsClosed {z | exp z = 0} ∧
      (∀ z, exp z ≠ 0 → ∀ x, tracePeriodZeta L (z + Λ x) = tracePeriodZeta L z + quasi x) ∧
      (∀ z, exp z ≠ 0 → HasDerivAt (tracePeriodZeta L) (-℘[L] z) z) := by
  have ker : {z | exp z = 0} = (L.lattice : Set ℂ) := by
    rw [← periods]
    exact Set.ext exactness
  have avoid (z : ℂ) (hz : exp z ≠ 0) : z ∉ L.lattice := by
    change z ∉ (L.lattice : Set ℂ)
    rw [← ker]
    exact hz
  let l : ℤ × ℤ →+ L.lattice.toAddSubgroup :=
    Λ.codRestrict L.lattice.toAddSubgroup (fun x => by
      change Λ x ∈ (L.lattice : Set ℂ)
      rw [← periods]
      exact ⟨x,rfl⟩)
  obtain ⟨η,hη⟩ := trace_period_quasi L (tracePeriodZeta L) (trace_period_zeta_deriv L)
  exact ⟨η.comp l,ker.symm ▸ L.isClosed_lattice,
    fun z hz x => hη z (avoid z hz) (l x),
    fun z hz => trace_period_zeta_deriv L z (avoid z hz)⟩

#print axioms entry75PeriodZeta
end Q484.JointCrystal
