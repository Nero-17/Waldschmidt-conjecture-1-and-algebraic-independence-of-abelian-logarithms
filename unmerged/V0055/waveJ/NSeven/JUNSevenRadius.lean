import JTNSevenRadius
import JTNSevenDomain
namespace Q484.AddGauss
theorem n7_p_multiple_iterate {L V : Type*} [NontriviallyNormedField L]
    [NormedAddCommGroup V] [NormedSpace L V] [IsUltrametricDist V]
    (F : V → V → V) (p : ℕ) (C r : ℝ) (hC : 0 ≤ C)
    (hr : C * r < ‖(p : L)‖) (hp : ‖(p : L)‖ < 1)
    (hF : ∀ u v, ‖u‖ ≤ r → ‖v‖ ≤ r →
      ‖F u v - (u + v)‖ ≤ C * (max ‖u‖ ‖v‖) ^ 2)
    {z : V} (hz : ‖z‖ ≤ r) (n : ℕ) :
    ‖n7_recursive_multiple F z p - (p : L) • z‖ ≤ C * ‖z‖ ^ 2 ∧
    ‖(fun x => n7_recursive_multiple F x p)^[n] z‖ ≤ ‖(p : L)‖ ^ n * ‖z‖ ∧
    ‖(fun x => n7_recursive_multiple F x p)^[n] z‖ ≤ r := by
  have hmul (x : V) (hx : ‖x‖ ≤ r) :
      ‖n7_recursive_multiple F x p - (p : L) • x‖ ≤ C * ‖x‖ ^ 2 := by
    have hs := (mul_le_mul_of_nonneg_left hx hC).trans (hr.trans hp).le
    rw [Nat.cast_smul_eq_nsmul]
    exact (n7_multiple_error F C r hC hF x hx hs p).2
  exact ⟨hmul z hz, Q484.Main.jtNSeven_iterate_bound
    (f := fun x => n7_recursive_multiple F x p) hC hr hp hmul hz n⟩
end Q484.AddGauss
