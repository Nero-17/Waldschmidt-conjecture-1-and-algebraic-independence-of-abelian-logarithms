import JVNSevenOutputs
import JUNSevenRadius
open Filter Topology
namespace Q484.AddGauss

theorem n7_multiple_preserves_law {V : Type*} [NormedAddCommGroup V]
    (F : V → V → V) (r : ℝ)
    (closed : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F x y‖ ≤ r)
    (zero : F 0 0 = 0)
    (comm : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → F x y = F y x)
    (assoc : ∀ x y z, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖z‖ ≤ r →
      F (F x y) z = F x (F y z))
    (x y : V) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (p : ℕ) :
    n7_recursive_multiple F (F x y) p =
      F (n7_recursive_multiple F x p) (n7_recursive_multiple F y p) := by
  have inside (z : V) (hz : ‖z‖ ≤ r) (k : ℕ) :
      ‖n7_recursive_multiple F z k‖ ≤ r := by
    induction k with
    | zero => simpa [n7_recursive_multiple] using (norm_nonneg z).trans hz
    | succ k ih => exact closed _ _ ih hz
  induction p with
  | zero => exact zero.symm
  | succ p ih =>
    have ha := inside x hx p
    have hb := inside y hy p
    simp only [n7_recursive_multiple, ih]
    rw [assoc _ _ _ ha hb (closed _ _ hx hy),
      ← assoc _ _ _ hb hx hy, comm _ _ hb hx,
      assoc _ _ _ hx hb hy, ← assoc _ _ _ ha hx (closed _ _ hb hy)]

theorem n7_limit_preserves_law {L V : Type*} [NontriviallyNormedField L]
    [NormedAddCommGroup V] [NormedSpace L V] [IsUltrametricDist V]
    (F : V → V → V) (p : ℕ) (C r : ℝ) (hC : 0 ≤ C)
    (hr : C * r < ‖(p : L)‖) (hp : ‖(p : L)‖ < 1)
    (quad : ∀ u v, ‖u‖ ≤ r → ‖v‖ ≤ r →
      ‖F u v - (u + v)‖ ≤ C * (max ‖u‖ ‖v‖) ^ 2)
    (closed : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F x y‖ ≤ r)
    (comm : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → F x y = F y x)
    (assoc : ∀ x y z, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖z‖ ≤ r →
      F (F x y) z = F x (F y z))
    (f : V → V) (x y : V) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    (lim : ∀ z ∈ ({x,y,F x y} : Set V), Tendsto
      (fun n : ℕ => ((p : L) ^ n)⁻¹ • (fun w => n7_recursive_multiple F w p)^[n] z)
      atTop (𝓝 (f z))) : f (F x y) = f x + f y := by
  have h := (norm_nonneg x).trans hx
  have h0 : ‖(0 : V)‖ ≤ r := by simpa using h
  have hz : F 0 0 = 0 := by simpa using quad 0 0 h0 h0
  have hn : (p : L) ≠ 0 := norm_pos_iff.mp ((mul_nonneg hC h).trans_lt hr)
  exact n7_normalized_limit_of_local_law F (fun w => n7_recursive_multiple F w p)
    f x y (p : L) hn hp C r hC hx hy
    (fun z hZ n => (n7_p_multiple_iterate (L := L) F p C r hC hr hp quad hZ n).2.1)
    (fun a b ha hb => n7_multiple_preserves_law F r closed hz comm assoc a b ha hb p)
    quad lim

end Q484.AddGauss
