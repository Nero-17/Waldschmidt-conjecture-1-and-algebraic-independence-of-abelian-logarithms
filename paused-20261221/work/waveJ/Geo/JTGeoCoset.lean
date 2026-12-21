import JSGeoCoset

open NumberField
namespace Q484.Refs25
variable {K : Type} [Field K] [NumberField K]

def JTGeoBalls (s : Finset (FinitePlace K)) (c : FinitePlace K → K)
    (r : FinitePlace K → ℝ) : Set K :=
  {x | (∀ v ∈ s, v (x - c v) ≤ r v) ∧ (∀ v ∉ s, v x ≤ 1)}

variable (s : Finset (FinitePlace K)) (c d : FinitePlace K → K)
    (r t : FinitePlace K → ℝ)
    (hr : ∀ v ∈ s, 0 ≤ r v) (ht : ∀ v ∈ s, 0 ≤ t v)
    (ξ : K)

theorem JTGeoBalls_mem (hξ : ξ ∈ JTGeoBalls s c r) (x : K) :
    x ∈ JTGeoBalls s c r ↔ x - ξ ∈ JSGeoBallLattice s r hr := by
  unfold JTGeoBalls
  rw [JSGeoBall_coset s c r hr ξ hξ.1 hξ.2]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [add_sub_cancel_left]
    exact hy
  · intro hx
    exact ⟨x - ξ, hx, by abel⟩

theorem JTGeoBalls_inter_mem (hξ : ξ ∈ JTGeoBalls s c r ∩ JTGeoBalls s d t)
    (x : K) :
    x ∈ JTGeoBalls s c r ∩ JTGeoBalls s d t ↔
      x - ξ ∈ JSGeoBallLattice s (fun v => min (r v) (t v))
        (fun v hv => le_min (hr v hv) (ht v hv)) := by
  rw [Set.mem_inter_iff, JTGeoBalls_mem s c r hr ξ hξ.1 x,
    JTGeoBalls_mem s d t ht ξ hξ.2 x]
  constructor
  · rintro ⟨⟨hx, hout⟩, ⟨hy, _⟩⟩
    exact ⟨fun v hv => le_min (hx v hv) (hy v hv), hout⟩
  · rintro ⟨hx, hout⟩
    exact ⟨⟨fun v hv => (hx v hv).trans (min_le_left _ _), hout⟩,
      ⟨fun v hv => (hx v hv).trans (min_le_right _ _), hout⟩⟩

theorem JTGeoBalls_inter (hξ : ξ ∈ JTGeoBalls s c r ∩ JTGeoBalls s d t) :
    JTGeoBalls s c r ∩ JTGeoBalls s d t =
      (fun y : K => ξ + y) '' (JSGeoBallLattice s (fun v => min (r v) (t v))
        (fun v hv => le_min (hr v hv) (ht v hv)) : Set K) := by
  ext x
  rw [JTGeoBalls_inter_mem s c d r t hr ht ξ hξ x]
  constructor
  · intro hx
    exact ⟨x - ξ, hx, by abel⟩
  · rintro ⟨y, hy, rfl⟩
    rw [add_sub_cancel_left]
    exact hy

end Q484.Refs25
