import JYNSevenCoord
import JYNSevenRadius
open Filter Topology
namespace Q484.AddGauss
variable {V : Type*} [NormedAddCommGroup V] [IsUltrametricDist V]
theorem jzNSeven_multiple_strict {L : Type*} [NontriviallyNormedField L]
    [NormedSpace L V] (F : V → V → V) (p : ℕ) (C r : ℝ)
    (hC : 0 ≤ C) (hr : C * r < ‖(p : L)‖) (hr0 : 0 < r) (hp : ‖(p : L)‖ < 1)
    (h0 : F 0 0 = 0)
    (hF : ∀ a b x y, ‖a‖ ≤ r → ‖b‖ ≤ r → ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖(F a x - (a + x)) - (F b y - (b + y))‖ ≤
        C * max (max ‖a‖ ‖x‖) (max ‖b‖ ‖y‖) * max ‖a - b‖ ‖x - y‖)
    (g : V → V) (lim : ∀ x : V, ‖x‖ ≤ r →
      Tendsto (fun n : ℕ => ((p : L) ^ n)⁻¹ •
        (fun z => n7_recursive_multiple F z p)^[n] x) atTop (𝓝 (g x))) :
    HasStrictFDerivAt g (ContinuousLinearMap.id L V) 0 := by
  have hz (k : ℕ) : n7_recursive_multiple F 0 k = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [n7_recursive_multiple, ih, h0]
  refine n7_pair_iterate_strict (q := (p : L)) (f := fun z => n7_recursive_multiple F z p)
    hC hr hr0 hp (hz p) ?_ g ?_
  · intro x y hx hy
    simpa only [Nat.cast_smul_eq_nsmul] using
      (jyNSeven_multiple_pair F C r hC (hr.trans hp).le h0 hF hx hy p).2.2.2
  · filter_upwards [Metric.ball_mem_nhds (0 : V) hr0] with x hx
    exact lim x (show ‖x‖ < r by simpa only [Metric.mem_ball, dist_zero_right] using hx).le
end Q484.AddGauss
