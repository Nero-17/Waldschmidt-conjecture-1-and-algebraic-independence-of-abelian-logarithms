import JVNSevenRadius
import JWNSevenOutputs

open Filter Topology
namespace Q484.AddGauss

theorem n7_exists_local_log {L V : Type*} [NontriviallyNormedField L]
    [NormedAddCommGroup V] [NormedSpace L V] [IsUltrametricDist V] [CompleteSpace V]
    (F : V → V → V) (p : ℕ) (C r : ℝ) (hC : 0 ≤ C)
    (hr : C * r < ‖(p : L)‖) (hp : ‖(p : L)‖ < 1)
    (quad : ∀ u v, ‖u‖ ≤ r → ‖v‖ ≤ r →
      ‖F u v - (u + v)‖ ≤ C * (max ‖u‖ ‖v‖) ^ 2)
    (closed : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F x y‖ ≤ r)
    (comm : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → F x y = F y x)
    (assoc : ∀ x y z, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖z‖ ≤ r →
      F (F x y) z = F x (F y z)) :
    ∃ f : V → V, (∀ z, r < ‖z‖ → f z = 0) ∧
      (∀ z, ‖z‖ ≤ r → Tendsto
        (fun n : ℕ => ((p : L) ^ n)⁻¹ •
          (fun w => n7_recursive_multiple F w p)^[n] z) atTop (𝓝 (f z))) ∧
      ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → f (F x y) = f x + f y := by
  classical
  have point (z : V) : ∃ a : V, (r < ‖z‖ → a = 0) ∧
      (‖z‖ ≤ r → Tendsto (fun n : ℕ => ((p : L) ^ n)⁻¹ •
        (fun w => n7_recursive_multiple F w p)^[n] z) atTop (𝓝 a)) := by
    by_cases hz : ‖z‖ ≤ r
    · obtain ⟨a,ha⟩ := n7_p_multiple_limit (L := L) F p C r hC hr hp quad hz
      exact ⟨a,fun h => False.elim (not_lt_of_ge hz h),fun _ => ha⟩
    · exact ⟨0,fun _ => rfl,fun h => False.elim (hz h)⟩
  choose f outside lim using point
  refine ⟨f,outside,lim,?_⟩
  intro x y hx hy
  apply n7_limit_preserves_law (L := L) F p C r hC hr hp quad closed comm assoc f x y hx hy
  intro z hz
  apply lim z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · exact hx
  · exact hy
  · exact closed _ _ hx hy

end Q484.AddGauss
