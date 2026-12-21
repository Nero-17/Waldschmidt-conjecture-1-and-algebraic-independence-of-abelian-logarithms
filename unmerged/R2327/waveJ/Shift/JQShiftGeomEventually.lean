import JLShiftSparse
import JPShiftGeomCast
open Filter
namespace Q484.Main
theorem shift_geom_eventually (n C g : ℕ) (hg : 0 < g) (L : ℕ → ℕ)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (L N : ℝ) ≤ (N : ℝ) ^ ε) :
    ∀ᶠ N : ℕ in atTop, ((n+1) * (L N).choose (g+1) * C + (L N)^2) * 3 < N^2 := by
  filter_upwards [Q484.Shift.sparse_collision_room g hg (((n+1 : ℕ) : ℝ) * C)
    (fun N => (L N : ℝ)) (fun N => Nat.cast_nonneg _) hsmall] with N h
  exact shift_geom_cast (n+1) C (L N) g _ N le_rfl h
end Q484.Main
#print axioms Q484.Main.shift_geom_eventually
