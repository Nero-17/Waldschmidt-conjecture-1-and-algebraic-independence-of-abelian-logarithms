import Q484.Curve.LocalOrder
import Q484.Curve.AlgebraicOrder
import Mathlib.RingTheory.PowerSeries.Inverse

namespace Q484.Curve
open PowerSeries

theorem jac_parameter_ideal {K : Type*} [Field K] (I : Ideal (PowerSeries K))
    (h : ExactSeriesOrder I 1) : I = RingHom.ker (constantCoeff (R := K)) := by
  have sub : I ≤ RingHom.ker (constantCoeff (R := K)) := by
    intro f hf
    exact (show constantCoeff f = 0 by simpa only [coeff_zero_eq_constantCoeff] using h.1 hf 0 (by decide))
  refine le_antisymm sub ?_
  obtain ⟨f,hf,hn⟩ := Set.not_subset.mp (show ¬ (I : Set (PowerSeries K)) ⊆ (vanishingSeries K (1+1) : Set (PowerSeries K)) from h.2)
  obtain ⟨u,rfl⟩ := X_dvd_iff.mpr (show constantCoeff f = 0 from sub hf)
  have hu : IsUnit u := by
    rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
    intro hz
    apply hn
    intro i hi
    interval_cases i
    · exact h.1 hf 0 (by decide)
    · rw [coeff_succ_X_mul,coeff_zero_eq_constantCoeff,hz]
  have hx : X ∈ I := by
    obtain ⟨v,hv⟩ := hu.exists_right_inv
    simpa only [mul_assoc,hv,mul_one] using I.mul_mem_right v hf
  intro g hg
  obtain ⟨v,rfl⟩ := X_dvd_iff.mpr (show constantCoeff g = 0 from hg)
  exact I.mul_mem_right v hx

/-- §12. The algebraic branch uses the first algebraic jet, base point
freeness and the vanishing of the fixed subspace. The other branch uses
the dominant incidence bound at a transcendental point. -/
theorem jac_local_reduced {ι K E F : Type*} [Fintype ι] [Field K] [CharZero K]
    [AddCommGroup E] [Module K E] [AddCommGroup F]
    (V : Submodule K E) (c : ℕ → E) (hzero : c 0 ∈ V)
    (embed : F →+ E) (fixed : ∀ v, embed v ∈ V → v = 0)
    (n b m g rank : ℕ) (hg : g = Fintype.card ι * n * (b * n))
    (hr : rank = Fintype.card ι * n * (m * n)) (hgap : rank + 2 ≤ g)
    (branches : (∃ v, c 1 = embed v ∧ v ≠ 0) ∨
      ∃ s : ι → ℕ, (∀ i, 1 ≤ s i) ∧ (differentialCoeffs c 0 ∈ V →
        DominantCurveIncidence (fun _ => m * n) (fun _ => b * n) s)) :
    annihilatorIdeal V c = RingHom.ker (constantCoeff (R := K)) := by
  apply jac_parameter_ideal
  rcases branches with ⟨v,hv,ne⟩ | ⟨s,hs,hvalue⟩
  · apply annihilator_ideal_order
    rw [annihilator_order_iff]
    refine ⟨fun j hj => ?_,fun h => ne (fixed v (hv ▸ h))⟩
    rw [show j = 0 by omega]
    exact hzero
  · exact local_simple_rational V c hzero n b m g rank s hg hr hgap hs hvalue
end Q484.Curve

