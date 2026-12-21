import JUNSevenRadius
import JUNSevenDomain
open Filter Topology
namespace Q484.AddGauss
theorem n7_p_multiple_limit {L V : Type*} [NontriviallyNormedField L]
    [NormedAddCommGroup V] [NormedSpace L V] [IsUltrametricDist V] [CompleteSpace V]
    (F : V → V → V) (p : ℕ) (C r : ℝ) (hC : 0 ≤ C)
    (hr : C * r < ‖(p : L)‖) (hp : ‖(p : L)‖ < 1)
    (hF : ∀ u v, ‖u‖ ≤ r → ‖v‖ ≤ r →
      ‖F u v - (u + v)‖ ≤ C * (max ‖u‖ ‖v‖) ^ 2)
    {z : V} (hz : ‖z‖ ≤ r) :
    ∃ y : V, Tendsto (fun n : ℕ => ((p : L) ^ n)⁻¹ •
      (fun x => n7_recursive_multiple F x p)^[n] z) atTop (𝓝 y) := by
  exact Q484.Main.juNSeven_normalized_limit
    (f := fun x => n7_recursive_multiple F x p) (q := (p : L)) hC hr hp
    (fun x hx => (n7_p_multiple_iterate (L := L) F p C r hC hr hp hF hx 0).1) hz
end Q484.AddGauss
