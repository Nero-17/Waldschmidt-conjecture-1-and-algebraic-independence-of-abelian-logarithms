import Q484.HeightFull.VectorPeriodic
import Q484.HeightFull.VectorSigmaBasis

namespace Q484.HeightFull
open Q484.Height Filter Topology
set_option maxHeartbeats 1400000

theorem actualBostPeriodLeg {S : ℂ → ℂ} {Λ η : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S Λ η) (L : PeriodPair)
    (zeros : ∀ z, S z = 0 ↔ z ∈ L.lattice)
    (period : ∀ z, z ∈ L.lattice ↔ ∃ v, Λ v = z)
    (inj : Function.Injective Λ) :
    ∃ a b, Λ a * η b ≠ Λ b * η a := by
  by_contra! he
  have hn : Λ (1,0) ≠ 0 := by
    intro e
    exact one_ne_zero (congrArg Prod.fst (inj (e.trans (map_zero Λ).symm)))
  let c := η (1,0) / Λ (1,0)
  have prop (v) : η v = c * Λ v := by
    unfold c
    field_simp
    linear_combination he (1,0) v
  let f := fun z : ℂ => S z * S (-z) * Complex.exp (-c*z^2)
  have df : Differentiable ℂ f := by
    have hs := h.diff
    unfold f
    fun_prop
  have per (w : ℂ) (hw : w ∈ L.lattice) (z : ℂ) : f (z+w) = f z := by
    obtain ⟨v,rfl⟩ := (period w).mp hw
    obtain ⟨k,_,hs⟩ := h.shift v
    have hs' := hs (-(z + Λ v))
    rw [show -(z + Λ v) + Λ v = -z by ring] at hs'
    have e : Complex.exp (η v*z) * Complex.exp (-c*(z+Λ v)^2) =
        Complex.exp (η v * -(z+Λ v)) * Complex.exp (-c*z^2) := by
      rw [← Complex.exp_add, ← Complex.exp_add, prop]
      congr 1
      ring
    unfold f
    rw [hs z, hs']
    linear_combination k * S z * S (-(z+Λ v)) * e
  obtain ⟨z,hz⟩ : ∃ z, S z ≠ 0 := by
    by_contra! hz
    have e := h.one
    rw [show S = fun _ => 0 from funext hz, deriv_const'] at e
    exact zero_ne_one e
  have hz' : S (-z) ≠ 0 := by
    intro e
    exact hz ((zeros _).mpr (by simpa using L.lattice.neg_mem ((zeros _).mp e)))
  have nz : f z ≠ 0 := mul_ne_zero (mul_ne_zero hz hz') (Complex.exp_ne_zero _)
  apply nz
  rw [vectorPeriodic L f df per z]
  simp [f,h.zero]

#print axioms actualBostPeriodLeg
end Q484.HeightFull
