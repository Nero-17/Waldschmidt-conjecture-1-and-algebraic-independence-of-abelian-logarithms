import Q484.HeightFull.SigmaPeriods
import Q484.HeightFull.ChartSlopeDisc
import Q484.HeightFull.VectorComplex
namespace Q484.HeightFull
open Q484.Height Q484.HeightGrid Filter Topology Q484.Crystal
set_option maxHeartbeats 1800000
variable {S D X Y ζ : ℂ → ℂ} {periods quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S periods quasi) (d : SlopeDisc S D X Y ζ ⊤)
include h d

private theorem planeEven (z : ℂ) (hz : S z ≠ 0) : X (-z) = X z := by
  have hn : S (-z) ≠ 0 := by rw [d.odd z trivial]; exact neg_ne_zero.mpr hz
  have e := d.diff z trivial (-z) trivial
  rw [add_neg_cancel,d.zero,zero_mul,d.coord _ trivial hn,d.coord _ trivial hz,
    d.odd z trivial] at e
  apply mul_right_cancel₀ (pow_ne_zero 4 hz)
  linear_combination -e

private theorem planeShift (v : ℤ × ℤ) (z : ℂ) (hz : S z ≠ 0) :
    ζ (z + periods v) = ζ z + quasi v := by
  obtain ⟨k,hk,hs⟩ := h.shift v
  have hn : S (z + periods v) ≠ 0 := by
    rw [hs]; exact mul_ne_zero (mul_ne_zero hk (Complex.exp_ne_zero _)) hz
  have left := (d.ds _ trivial hn).comp z ((hasDerivAt_id' z).add_const (periods v))
  have right := ((((hasDerivAt_id' z).const_mul (quasi v)).cexp).const_mul k).mul
    (d.ds z trivial hz)
  change HasDerivAt (fun x => S (x + periods v)) _ z at left
  rw [show (fun x => S (x + periods v)) = _ from funext hs] at left
  have e := left.unique right
  apply mul_right_cancel₀ hn
  rw [hs] at e ⊢
  linear_combination e

theorem vectorPlaneParity (L : PeriodPair)
    (zeros : ∀ z, S z = 0 ↔ z ∈ L.lattice)
    (lat : ∀ z ∈ L.lattice, ∃ v, periods v = z) :
    ∃ eta : ℂ → ℂ, (∀ z ∉ L.lattice, ζ (-z) = -ζ z) ∧
      (∀ a ∈ L.lattice, ∀ z ∉ L.lattice, ζ (z+a) = ζ z + eta a) ∧
      (∀ z ∉ L.lattice, AnalyticAt ℂ ζ z) ∧
      (∀ z, S z = 0 → deriv S z ≠ 0) ∧
      (∀ z ∉ L.lattice, X (-z) = X z) ∧
      (∀ z ∉ L.lattice, Y (-z) = -Y z) := by
  classical
  have nz (z : ℂ) (hz : z ∉ L.lattice) := mt (zeros z).mp hz
  have neg (z : ℂ) (hz : S z ≠ 0) : S (-z) ≠ 0 := by
    rw [d.odd z trivial]; exact neg_ne_zero.mpr hz
  refine ⟨fun a => if ha : a ∈ L.lattice then quasi (lat a ha).choose else 0,
    ?_,?_,?_,h.simple,fun z hz => planeEven h d z (nz z hz),?_⟩
  · intro z hz
    have hs := nz z hz
    have left := (d.ds _ trivial (neg z hs)).comp z (hasDerivAt_id' z).neg
    change HasDerivAt (fun x => S (-x)) _ z at left
    rw [show (fun x => S (-x)) = -S from funext fun x => d.odd x trivial] at left
    have e := left.unique (d.ds z trivial hs).neg
    rw [d.odd z trivial] at e
    apply mul_right_cancel₀ hs
    linear_combination e
  · intro a ha z hz
    simp only [dif_pos ha]
    simpa only [(lat a ha).choose_spec] using planeShift h d (lat a ha).choose z (nz z hz)
  · intro z hz
    have he : (fun t => deriv S t / S t) =ᶠ[𝓝 z] ζ := by
      filter_upwards [(h.diff z).continuousAt.eventually_ne (nz z hz)] with t ht
      rw [(d.ds t trivial ht).deriv,mul_div_cancel_right₀ _ ht]
    exact (((h.diff.analyticAt z).deriv).div (h.diff.analyticAt z) (nz z hz)).congr he
  · intro z hz
    have hs := nz z hz
    have left := (d.dx _ trivial (neg z hs)).comp z (hasDerivAt_id' z).neg
    have he : (fun x => X (-x)) =ᶠ[𝓝 z] X := by
      filter_upwards [(h.diff z).continuousAt.eventually_ne hs] with x hx
      exact planeEven h d x hx
    have e := left.unique ((d.dx z trivial hs).congr_of_eventuallyEq he)
    linear_combination -e

#print axioms vectorPlaneParity
end Q484.HeightFull
