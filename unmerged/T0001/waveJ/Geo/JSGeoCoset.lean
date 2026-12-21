import JLGeoBallCommon
open NumberField
namespace Q484.Refs25
variable {K : Type} [Field K] [NumberField K]
private theorem JSGeoBall_sub (v : FinitePlace K) (x y : K) (r : ℝ)
    (hx : v x ≤ r) (hy : v y ≤ r) : v (x - y) ≤ r := by
  rw [← FinitePlace.norm_embedding_eq v] at hx hy ⊢
  rw [map_sub, ← dist_eq_norm]
  exact (IsUltrametricDist.dist_triangle_max _ 0 _).trans
    (max_le (by simpa using hx) (by simpa using hy))
def JSGeoBallLattice (s : Finset (FinitePlace K))
    (radius : FinitePlace K → ℝ) (hr : ∀ v ∈ s, 0 ≤ radius v) :
    AddSubgroup K where
  carrier := {x | (∀ v ∈ s, v x ≤ radius v) ∧ (∀ v ∉ s, v x ≤ 1)}
  zero_mem' := by
    exact ⟨fun v hv => by simpa using hr v hv, fun v _ => by simp⟩
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    constructor
    · intro v hv
      simpa using JSGeoBall_sub v x (-y) (radius v) (hx v hv)
        (by simpa using hy v hv)
    · intro v hv
      simpa using JSGeoBall_sub v x (-y) 1 (hx' v hv)
        (by simpa using hy' v hv)
  neg_mem' := by
    rintro x ⟨hx, hx'⟩
    exact ⟨fun v hv => by simpa using hx v hv, fun v hv => by simpa using hx' v hv⟩

theorem JSGeoBall_coset (s : Finset (FinitePlace K))
    (center : FinitePlace K → K) (radius : FinitePlace K → ℝ)
    (hr : ∀ v ∈ s, 0 ≤ radius v) (ξ : K)
    (hξ : ∀ v ∈ s, v (ξ - center v) ≤ radius v)
    (hξ' : ∀ v ∉ s, v ξ ≤ 1) :
    {x : K | (∀ v ∈ s, v (x - center v) ≤ radius v) ∧
      (∀ v ∉ s, v x ≤ 1)} =
    (fun y : K => ξ + y) '' (JSGeoBallLattice s radius hr : Set K) := by
  ext x
  constructor
  · rintro ⟨hx, hx'⟩
    refine ⟨x - ξ, ⟨?_, ?_⟩, by abel⟩
    · intro v hv
      simpa only [sub_sub_sub_cancel_right] using
        JSGeoBall_sub v (x - center v) (ξ - center v) (radius v) (hx v hv) (hξ v hv)
    · exact fun v hv => JSGeoBall_sub v x ξ 1 (hx' v hv) (hξ' v hv)
  · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
    constructor
    · intro v hv
      rw [show ξ + y - center v = (ξ - center v) - (-y) by abel]
      exact JSGeoBall_sub v _ _ _ (hξ v hv) (by simpa using hy v hv)
    · intro v hv
      change v (ξ + y) ≤ 1
      rw [← sub_neg_eq_add]
      exact JSGeoBall_sub v _ _ _ (hξ' v hv) (by simpa using hy' v hv)
end Q484.Refs25
