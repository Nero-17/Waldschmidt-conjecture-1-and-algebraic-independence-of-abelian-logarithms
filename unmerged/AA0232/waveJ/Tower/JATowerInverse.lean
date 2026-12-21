import JZTowerAdd
import JZTowerSeries

namespace Q484.HeightGrid

variable {K G : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [AddCommGroup G]

/-- The coefficient indexed by i multiplies the term of degree i+1. -/
theorem towerIntegralInverseBound (b : ℕ → K) (hb : ∀ i, ‖b i‖ ≤ 1)
    (x y : K) (hx : ‖x‖ < 1)
    (inv : y = x * (∑' i, b i * x ^ i)) : ‖y‖ ≤ ‖x‖ := by
  have h := towerIntegralSeriesBound
    (fun u v : K => IsUltrametricDist.norm_add_le_max u v) b x _ hb hx.le
    (towerIntegralSeriesHasSum b x hb hx)
  rw [inv, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg x) h

def towerIntegralInverseBall (N : ℕ) (D : AddSubgroup G) (T : G → K)
    (hN : 0 < ‖(N : K)‖) (h0 : T 0 = 0)
    (small : ∀ u ∈ D, ‖T u‖ < 1)
    (a : ℕ × ℕ → K) (ha : ∀ i, ‖a i‖ ≤ 1) (hzero : a (0, 0) = 0)
    (hs : ∀ u ∈ D, ∀ v ∈ D,
      HasSum (fun i : ℕ × ℕ => a i * T u ^ i.1 * T v ^ i.2) (T (u + v)))
    (b : ℕ → K) (hb : ∀ i, ‖b i‖ ≤ 1)
    (inv : ∀ u ∈ D, T (-u) = T u * (∑' i, b i * T u ^ i)) :
    AddSubgroup G :=
  towerIntegralAddBall N D T hN h0 (fun u hu => (small u hu).le)
    a ha hzero hs b_bound
where
  b_bound : ∀ u ∈ D, ‖T (-u)‖ ≤ ‖T u‖ :=
    fun u hu => towerIntegralInverseBound b hb (T u) _ (small u hu) (inv u hu)

theorem towerInverseRadius (N : ℕ) (x : K) (hx : ‖x‖ < ‖(N : K)‖) :
    ‖x‖ < 1 := by
  apply hx.trans_le
  clear hx
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ih (le_of_eq norm_one))

#print axioms towerIntegralInverseBound
end Q484.HeightGrid
