import Q484.JointCrystal.Entry75LocalCoords
namespace Q484.ChartPhysical
open Q484.Crystal Q484.JointCrystal Filter Topology
open scoped PeriodPair
noncomputable section

theorem threeGridXY (W : WeierstrassCurve ℂ) (exp : ℂ →+ W.toAffine.Point)
    (pp : PeriodPair)
    (param : ∀ v ∉ pp.lattice,
      let x := ℘[pp] v - W.b₂ / 12
      let y := (℘'[pp] v - W.a₁*x - W.a₃) / 2
      ∃ hn : W.toAffine.Nonsingular x y, exp v = .some x y hn)
    (z : ℂ) (hz : z ∉ pp.lattice) :
    let x := fun w => affineCoords W.toAffine (exp w) false
    let y := fun w => affineCoords W.toAffine (exp w) true
    let dx := 2 * y z + W.a₁ * x z + W.a₃
    HasDerivAt x dx z ∧
      HasDerivAt y ((6 * (x z + W.b₂ / 12)^2 - pp.g₂ / 2 - W.a₁ * dx) / 2) z := by
  intro x y dx
  obtain ⟨localX,_,he⟩ := entry75LocalCoords W exp pp param z hz
  have hx : x =ᶠ[𝓝 z] fun w => ℘[pp] w - W.b₂ / 12 := localX.mono fun _ h => h.2
  have hd : HasDerivAt x dx z := by
    change HasDerivAt x (2 * y z + W.a₁ * x z + W.a₃) z
    change 2 * y z + W.a₁ * x z + W.a₃ = ℘'[pp] z at he
    rw [he]
    exact ((trace_period_dx pp z hz).sub_const _).congr_of_eventuallyEq hx
  have hy : y =ᶠ[𝓝 z] fun w => (℘'[pp] w - W.a₁ * x w - W.a₃) / 2 := by
    have good : ∀ᶠ w in 𝓝 z, w ∉ pp.lattice := pp.isClosed_lattice.isOpen_compl.mem_nhds hz
    filter_upwards [good] with w hw
    obtain ⟨hn,eq⟩ := param w hw
    unfold x y
    rw [eq]
    rfl
  refine ⟨hd,?_⟩
  have h : x z + W.b₂ / 12 = ℘[pp] z := by rw [hx.eq_of_nhds]; exact sub_add_cancel _ _
  rw [h]
  exact ((((trace_period_dy pp z hz).sub (hd.const_mul W.a₁)).sub_const W.a₃).div_const 2).congr_of_eventuallyEq hy
#print axioms threeGridXY
end
end Q484.ChartPhysical
