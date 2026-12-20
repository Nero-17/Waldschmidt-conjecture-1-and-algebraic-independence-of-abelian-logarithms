import Q484.HeightFull.VectorPeriodic
import Q484.HeightFull.VectorFill

namespace Q484.HeightFull
open Filter Topology Q484.Crystal
open scoped Classical

theorem vectorPoleNonzero (L : PeriodPair) (Λ η : ℤ × ℤ →+ ℂ)
    (lat : ∀ w, w ∈ L.lattice ↔ ∃ a, Λ a = w)
    (a b : ℤ × ℤ) (leg : Λ a * η b ≠ Λ b * η a)
    (ζ f p : ℂ → ℂ)
    (dz : ∀ z ∉ L.lattice, DifferentiableAt ℂ ζ z)
    (df : ∀ z ∉ L.lattice, DifferentiableAt ℂ f z)
    (quasi : ∀ v, ∀ z ∉ L.lattice, ζ (z + Λ v) = ζ z + η v)
    (per : ∀ v, ∀ z ∉ L.lattice, f (z + Λ v) = f z)
    (rz : ∃ g, AnalyticAt ℂ g 0 ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ), g z = ζ z - p z)
    (rf : ∃ g, AnalyticAt ℂ g 0 ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ), g z = f z - p z) : False := by
  obtain ⟨g,hg,eg⟩ := rz
  obtain ⟨h,hh,eh⟩ := rf
  let D := fun z => ζ z - f z
  have hd (z) (hz : z ∉ L.lattice) : DifferentiableAt ℂ D z := (dz z hz).sub (df z hz)
  have shift (v) (z) (hz : z ∉ L.lattice) : D (z + Λ v) = D z + η v := by
    unfold D
    rw [quasi v z hz,per v z hz]
    ring
  have away (v) (z) (hz : z ∉ L.lattice) : z + Λ v ∉ L.lattice := by
    intro e
    exact hz (by simpa using L.lattice.sub_mem e ((lat _).mpr ⟨v,rfl⟩))
  have dp (w) (hw : w ∈ L.lattice) (z) (hz : z ∉ L.lattice) :
      deriv D (z+w) = deriv D z := by
    obtain ⟨v,rfl⟩ := (lat _).mp hw
    have e : (fun x => D (x + Λ v)) =ᶠ[𝓝 z] fun x => D x + η v := by
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with x hx
      exact shift v x hx
    have d := (hd _ (away v z hz)).hasDerivAt.comp z ((hasDerivAt_id' z).add_const (Λ v))
    rw [mul_one] at d
    exact (d.congr_of_eventuallyEq e.symm).unique ((hd z hz).hasDerivAt.add_const (η v))
  have e : D =ᶠ[𝓝[≠] 0] g - h := by
    filter_upwards [eg,eh] with z ez ef
    simp only [D,Pi.sub_apply,ez,ef,sub_sub_sub_cancel_right]
  have ed : deriv D =ᶠ[𝓝[≠] 0] deriv (g - h) := by
    rw [eventuallyEq_nhdsWithin_iff] at e
    filter_upwards [(eventually_eventually_nhds.mpr e).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hz hn
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hz,isOpen_compl_singleton.mem_nhds hn] with y hy ne
    exact hy ne
  obtain ⟨F,dF,pF,eF⟩ := vectorFill L (deriv D) (deriv (g-h)) (by
    intro z hz
    have da : DifferentiableOn ℂ D (↑L.lattice : Set ℂ)ᶜ :=
      fun x hx => (hd x hx).differentiableWithinAt
    exact (da.analyticAt (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).deriv.differentiableAt)
    dp (hg.sub hh).deriv.differentiableAt ed
  have hc (z) (hz : z ∉ L.lattice) : HasDerivAt (fun x => D x - F 0 * x) 0 z := by
    have d := (hd z hz).hasDerivAt.sub ((hasDerivAt_id' z).const_mul (F 0))
    rw [mul_one,← eF z hz,vectorPeriodic L F dF pF z,sub_self] at d
    exact d
  obtain ⟨c,ce⟩ := L.isClosed_lattice.isOpen_compl.exists_is_const_of_deriv_eq_zero
    (trace_period_connected L) (f := fun z => D z - F 0 * z)
    (fun z hz => (hc z hz).differentiableAt.differentiableWithinAt)
    (fun {z} hz => (hc z hz).deriv)
  have out : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∉ L.lattice := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
      self_mem_nhdsWithin] with z hz hn
    exact fun h => hz ⟨h,hn⟩
  obtain ⟨z,hz⟩ := out.exists
  have eq (v) : η v = F 0 * Λ v := by
    have q := ce _ (away v z hz)
    rw [shift v z hz] at q
    linear_combination q - ce z hz
  apply leg
  rw [eq a,eq b]
  ring

#print axioms vectorPoleNonzero
end Q484.HeightFull

