import JTGeoCoset

open NumberField
namespace Q484.Refs25
variable {K : Type} [Field K] [NumberField K] {ι : Type*}
    (a : Finset ι) (ha : a.Nonempty) (s : Finset (FinitePlace K))
    (c : ι → FinitePlace K → K) (r : ι → FinitePlace K → ℝ)
    (hr : ∀ i ∈ a, ∀ v ∈ s, 0 ≤ r i v)
    (ξ : K) (hξ : ∀ i ∈ a, ξ ∈ JTGeoBalls s (c i) (r i))

include hξ in
theorem JUGeoBalls_inter_mem (x : K) :
    x ∈ (⋂ i ∈ a, JTGeoBalls s (c i) (r i)) ↔
      x - ξ ∈ JSGeoBallLattice s (fun v => a.inf' ha (fun i => r i v))
        (fun v hv => Finset.le_inf' ha (fun i => r i v) (fun i hi => hr i hi v hv)) := by
  simp only [Set.mem_iInter]
  constructor
  · intro hx
    have hm : ∀ i, ∀ hi : i ∈ a, x - ξ ∈ JSGeoBallLattice s (r i) (hr i hi) :=
      fun i hi => (JTGeoBalls_mem s (c i) (r i) (hr i hi) ξ (hξ i hi) x).mp (hx i hi)
    obtain ⟨j, hj⟩ := ha
    exact ⟨fun v hv => Finset.le_inf' ⟨j, hj⟩ (fun i => r i v) (fun i hi => (hm i hi).1 v hv), (hm j hj).2⟩
  · rintro ⟨hx, hout⟩ i hi
    apply (JTGeoBalls_mem s (c i) (r i) (hr i hi) ξ (hξ i hi) x).mpr
    exact ⟨fun v hv => (hx v hv).trans (Finset.inf'_le (fun j => r j v) hi), hout⟩

include hξ in
theorem JUGeoBalls_inter :
    (⋂ i ∈ a, JTGeoBalls s (c i) (r i)) =
      (fun y : K => ξ + y) '' (JSGeoBallLattice s (fun v => a.inf' ha (fun i => r i v))
        (fun v hv => Finset.le_inf' ha (fun i => r i v) (fun i hi => hr i hi v hv)) : Set K) := by
  ext x
  rw [JUGeoBalls_inter_mem a ha s c r hr ξ hξ x]
  constructor
  · intro hx
    exact ⟨x - ξ, hx, by abel⟩
  · rintro ⟨y, hy, rfl⟩
    rw [add_sub_cancel_left]
    exact hy

end Q484.Refs25
