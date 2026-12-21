import JWNSevenDomain
import JYNSevenRadius

open Filter Topology
namespace Q484.AddGauss

theorem jzNSeven_multiple_limit {V L : Type*} [NormedAddCommGroup V]
    [IsUltrametricDist V] [CompleteSpace V] [NontriviallyNormedField L]
    [NormedSpace L V] (F : V → V → V) (p : ℕ) (C r : ℝ)
    (hC : 0 ≤ C) (hr : C * r < ‖(p : L)‖) (hp : ‖(p : L)‖ < 1)
    (h0 : F 0 0 = 0)
    (hF : ∀ a b x y, ‖a‖ ≤ r → ‖b‖ ≤ r → ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖(F a x - (a + x)) - (F b y - (b + y))‖ ≤
        C * max (max ‖a‖ ‖x‖) (max ‖b‖ ‖y‖) * max ‖a - b‖ ‖x - y‖) :
    ∃ g : V → V, (∀ x, ‖x‖ ≤ r →
      Tendsto (fun n : ℕ => ((p : L) ^ n)⁻¹ •
        (fun z => n7_recursive_multiple F z p)^[n] x) atTop (𝓝 (g x)) ∧
      g (n7_recursive_multiple F x p) = (p : L) • g x) ∧
      (∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖g x - g y‖ = ‖x - y‖) ∧
      Set.InjOn g {x | ‖x‖ ≤ r} := by
  have hzero (k : ℕ) : n7_recursive_multiple F 0 k = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [n7_recursive_multiple, ih, h0]
  refine Q484.Main.jwNSeven_limit_injective (q := (p : L))
    (f := fun z => n7_recursive_multiple F z p) hC hr hp (hzero p) ?_
  intro u v hu hv
  simpa only [Nat.cast_smul_eq_nsmul] using
    (jyNSeven_multiple_pair F C r hC (hr.trans hp).le h0 hF hu hv p).2.2.2

end Q484.AddGauss
