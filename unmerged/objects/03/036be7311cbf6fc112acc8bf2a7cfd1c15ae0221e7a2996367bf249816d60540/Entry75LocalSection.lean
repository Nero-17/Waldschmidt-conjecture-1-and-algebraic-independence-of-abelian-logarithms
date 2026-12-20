import Q484.JointCrystal.Entry75WpInverse
import Q484.JointCrystal.Entry75LocalSign
namespace Q484.JointCrystal
open Filter Q484.Crystal
open scoped Topology PeriodPair
set_option maxHeartbeats 1800000

theorem entry75LocalSection (W : WeierstrassCurve ℂ)
    (exp : ℂ →+ W.toAffine.Point) (L : PeriodPair)
    (w : ℂ) (hw : w ∉ L.lattice) (hn : ℘'[L] w ≠ 0)
    (near : ∀ᶠ v in 𝓝 w, exp v ≠ 0 ∧ affineCoords W.toAffine (exp v) false = ℘[L] v - W.b₂/12)
    (smooth : ∀ i, DifferentiableAt ℂ (fun v => affineCoords W.toAffine (exp v) i) w)
    (dy : 2 * affineCoords W.toAffine (exp w) true +
      W.a₁ * affineCoords W.toAffine (exp w) false + W.a₃ = ℘'[L] w)
    (Q : ℂ → W.toAffine.Point) (eq : exp w = Q 0)
    (nonzero : ∀ᶠ z in 𝓝 (0:ℂ), Q z ≠ 0)
    (diff : ∀ i, DifferentiableAt ℂ (fun z => affineCoords W.toAffine (Q z) i) 0) :
    ∃ h : ℂ → ℂ, DifferentiableAt ℂ h 0 ∧ h 0 = w ∧ ∀ᶠ z in 𝓝 (0:ℂ), exp (h z) = Q z := by
  obtain ⟨g,hg,dg,inv⟩ := entry75WpInverse L w hw hn
  let x := fun z => affineCoords W.toAffine (Q z) false + W.b₂/12
  have x0 : x 0 = ℘[L] w := by
    unfold x
    rw [← eq,near.self_of_nhds.2,sub_add_cancel]
  have dx : DifferentiableAt ℂ x 0 := (diff false).add_const _
  let h := fun z => g (x z)
  have h0 : h 0 = w := by simp only [h,x0,hg]
  have dh : DifferentiableAt ℂ h 0 := (show DifferentiableAt ℂ g (x 0) by rw [x0]; exact dg).comp 0 dx
  have ht : Tendsto h (𝓝 0) (𝓝 w) := h0 ▸ dh.continuousAt.tendsto
  have xt : Tendsto x (𝓝 0) (𝓝 (℘[L] w)) := x0 ▸ dx.continuousAt.tendsto
  have c (i : Bool) : ContinuousAt (fun z => affineCoords W.toAffine (exp (h z)) i) 0 :=
    by
      have hh : DifferentiableAt ℂ (fun v => affineCoords W.toAffine (exp v) i) (h 0) := by
        rw [h0]
        exact smooth i
      exact (hh.comp 0 dh).continuousAt
  refine ⟨h,dh,h0,entry75LocalSign W (fun z => exp (h z)) Q (by rw [h0,eq])
    ((ht.eventually near).mono fun _ e => e.1) nonzero ?_ (c false) (c true)
    (diff true).continuousAt (by rw [h0,dy]; exact hn)⟩
  filter_upwards [ht.eventually near,xt.eventually inv] with z hz hi
  change ℘[L] (h z) = x z at hi
  rw [hz.2,hi]
  exact add_sub_cancel_right _ _

#print axioms entry75LocalSection
end Q484.JointCrystal

