import Q484.Crystal.TracePeriodPair
import Q484.Crystal.AffineChart

namespace Q484.JointCrystal
open Filter Topology Q484.Crystal
open scoped PeriodPair

theorem entry75LocalCoords (W : WeierstrassCurve ℂ) (exp : ℂ →+ W.toAffine.Point)
    (pp : PeriodPair)
    (param : ∀ v ∉ pp.lattice,
      let x := ℘[pp] v - W.b₂ / 12
      let y := (℘'[pp] v - W.a₁*x - W.a₃) / 2
      ∃ hn : W.toAffine.Nonsingular x y, exp v = .some x y hn) :
    ∀ z ∉ pp.lattice,
      (∀ᶠ w in 𝓝 z, exp w ≠ 0 ∧ affineCoords W.toAffine (exp w) false = ℘[pp] w - W.b₂/12) ∧
      (∀ i, DifferentiableAt ℂ (fun w => affineCoords W.toAffine (exp w) i) z) ∧
      2 * affineCoords W.toAffine (exp z) true + W.a₁ * affineCoords W.toAffine (exp z) false +
        W.a₃ = ℘'[pp] z := by
  intro z hz
  have good : ∀ᶠ w in 𝓝 z, w ∉ pp.lattice := pp.isClosed_lattice.isOpen_compl.mem_nhds hz
  have localX : ∀ᶠ w in 𝓝 z, exp w ≠ 0 ∧ affineCoords W.toAffine (exp w) false = ℘[pp] w - W.b₂/12 := by
    filter_upwards [good] with w hw
    obtain ⟨hn,eq⟩ := param w hw
    rw [eq]
    exact ⟨(fun h => by cases h),rfl⟩
  have dx : DifferentiableAt ℂ (fun w => affineCoords W.toAffine (exp w) false) z :=
    ((trace_period_dx pp z hz).sub_const (W.b₂/12)).differentiableAt.congr_of_eventuallyEq
      (localX.mono fun _ h => h.2)
  have eqy : (fun w => affineCoords W.toAffine (exp w) true) =ᶠ[𝓝 z]
      fun w => (℘'[pp] w - W.a₁ * affineCoords W.toAffine (exp w) false - W.a₃) / 2 := by
    filter_upwards [good] with w hw
    obtain ⟨hn,eq⟩ := param w hw
    rw [eq]
    rfl
  refine ⟨localX,?_,?_⟩
  · rintro (_|_)
    · exact dx
    · exact ((((trace_period_dy pp z hz).differentiableAt.sub (dx.const_mul W.a₁)).sub
        (differentiableAt_const W.a₃)).div_const 2).congr_of_eventuallyEq eqy
  · have h : affineCoords W.toAffine (exp z) true =
        (℘'[pp] z - W.a₁ * affineCoords W.toAffine (exp z) false - W.a₃) / 2 := eqy.eq_of_nhds
    rw [h]
    ring

#print axioms entry75LocalCoords
end Q484.JointCrystal

