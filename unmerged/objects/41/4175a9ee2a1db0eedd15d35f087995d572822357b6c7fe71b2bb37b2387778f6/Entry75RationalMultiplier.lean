import Q484.JointCrystal.Entry75LocalSection
import Q484.JointCrystal.Entry75LocalChoose
import Q484.JointCrystal.Entry75LocalMultiplier
import Q484.JointCrystal.Entry75LocalRat
import Q484.JointCrystal.Entry75LocalCoords
namespace Q484.JointCrystal
open Filter Topology Q484.Crystal Q484.CrystalFull
open scoped PeriodPair
set_option maxHeartbeats 1600000

theorem entry75RationalMultiplier (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (exp : ℂ →+ W.toAffine.Point) (L : PeriodPair) (surj : Function.Surjective exp)
    (ker : ∀ z, exp z = 0 ↔ z ∈ L.lattice)
    (param : ∀ v ∉ L.lattice,
      let x := ℘[L] v - W.b₂ / 12
      let y := (℘'[L] v - W.a₁*x - W.a₃) / 2
      ∃ hn : W.toAffine.Nonsingular x y, exp v = .some x y hn)
    (fc : AddMonoid.End W.toAffine.Point) (rat : ∃ T, represents W T fc) :
    ∃ t : ℂ, ∀ z, exp (t*z) = fc (exp z) := by
  obtain ⟨T,graph⟩ := rat
  obtain ⟨z,w,good,hz,eq,hw,hn⟩ := entry75LocalChoose W exp L surj ker param fc graph _
    (entry75LocalRat W T fc graph)
  have zw : w ∉ L.lattice := fun h => hw ((ker w).mpr h)
  obtain ⟨near,smooth,_⟩ := entry75LocalCoords W exp L param z (fun h => hz ((ker z).mpr h))
  have sh : DifferentiableAt ℂ (fun x => x + z) 0 := differentiableAt_id.add_const z
  have ht : Tendsto (fun x => x + z) (𝓝 0) (𝓝 z) := by simpa using sh.continuousAt.tendsto
  obtain ⟨nonzero,diff⟩ := good (fun x => exp (x+z)) (by rw [zero_add])
    ((ht.eventually near).mono fun _ h => h.1)
    (by
      intro i
      have hi : DifferentiableAt ℂ (fun v => affineCoords W.toAffine (exp v) i) (0+z) := by
        rw [zero_add]; exact smooth i
      exact hi.comp 0 sh)
  obtain ⟨near',smooth',dy⟩ := entry75LocalCoords W exp L param w zw
  obtain ⟨h,dh,h0,hq⟩ := entry75LocalSection W exp L w zw hn near' smooth' dy
    (fun x => fc (exp (x+z))) (by rw [zero_add,eq]) nonzero diff
  apply entry75LocalMultiplier L exp fc ker
  refine ⟨fun x => h x - w, dh.sub_const _, sub_eq_zero.mpr h0, ?_⟩
  filter_upwards [hq] with x hx
  rw [map_sub,hx,eq,map_add,map_add,add_sub_cancel_right]

#print axioms entry75RationalMultiplier
end Q484.JointCrystal

