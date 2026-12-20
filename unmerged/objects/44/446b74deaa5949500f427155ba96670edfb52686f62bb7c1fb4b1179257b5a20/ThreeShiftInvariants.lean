import Q484.MixedSlots.ThreeShiftLocal
import Q484.CrystalFull.JetSectionShort

namespace Q484.MixedSlots
open Q484.Crystal Q484.CrystalFull Q484.JointCrystal Filter Topology
open scoped PeriodPair
noncomputable section
set_option maxHeartbeats 1600000

theorem threeShiftInvariants (W : WeierstrassCurve ℂ) (exp : ℂ →+ W.toAffine.Point)
    (pp : PeriodPair)
    (param : ∀ v ∉ pp.lattice,
      let x := ℘[pp] v - W.b₂ / 12
      let y := (℘'[pp] v - W.a₁*x - W.a₃) / 2
      ∃ hn : W.toAffine.Nonsingular x y, exp v = .some x y hn) :
    pp.g₂ = W.c₄ / 12 ∧ pp.g₃ = W.c₆ / 216 := by
  have eq (z : ℂ) (hz : z ∉ pp.lattice) :
      (pp.g₂ - W.c₄ / 12) * ℘[pp] z + (pp.g₃ - W.c₆ / 216) = 0 := by
    obtain ⟨hx,_,hy⟩ := entry75LocalCoords W exp pp param z hz
    obtain ⟨hn,he⟩ := hx.self_of_nhds
    have hh := jetSection_short_curve W.toAffine (exp z) 0 hn
    change (2 * affineCoords W.toAffine (exp z) true + W.a₁ * affineCoords W.toAffine (exp z) false + W.a₃)^2 =
      4 * (affineCoords W.toAffine (exp z) false + W.b₂ / 12)^3 -
        2 * (W.c₄ / 24) * (affineCoords W.toAffine (exp z) false + W.b₂ / 12) - W.c₆ / 216 at hh
    rw [hy,he,sub_add_cancel] at hh
    linear_combination pp.derivWeierstrassP_sq z hz - hh
  have h₂ : pp.g₂ = W.c₄ / 12 := by
    by_contra h
    apply trace_period_not_const pp
    intro z hz
    have hd := ((trace_period_dx pp z hz).const_mul (pp.g₂ - W.c₄ / 12)).add_const
      (pp.g₃ - W.c₆ / 216)
    have he := hd.unique ((hasDerivAt_const z (0:ℂ)).congr_of_eventuallyEq (by
      filter_upwards [pp.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
      exact eq w hw))
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr h)
  refine ⟨h₂,?_⟩
  have he := eq _ pp.ω₁_div_two_notMem_lattice
  simpa only [h₂,sub_self,zero_mul,zero_add,sub_eq_zero] using he

#print axioms threeShiftInvariants
end
end Q484.MixedSlots

