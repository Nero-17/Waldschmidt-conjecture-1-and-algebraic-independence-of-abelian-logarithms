import Mathlib

namespace Q484.CrystalFull
open PowerSeries
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem jetShiftGauge_mul (A B : Matrix (Fin 2) (Fin 2) (PowerSeries K))
    (n : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hA : ∀ i j m, m ≤ n → ‖coeff m (A i j)‖ ≤ u)
    (hB : ∀ i j m, m ≤ n → ‖coeff m (B i j)‖ ≤ v)
    (i j : Fin 2) (m : ℕ) (hm : m ≤ n) :
    ‖coeff m ((A * B) i j)‖ ≤ u*v := by
  rw [Matrix.mul_apply,map_sum]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hu hv)
  intro k _
  rw [coeff_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hu hv)
  intro p hp
  have h : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [norm_mul]
  exact mul_le_mul (hA i k p.1 (by omega)) (hB k j p.2 (by omega)) (norm_nonneg _) hu

variable (A L B : Matrix (Fin 2) (Fin 2) (PowerSeries K)) {C D : ℝ}
    (hA : ∀ i j n, ‖coeff n (A i j)‖ ≤ D)
    (hL : ∀ i j n, ‖coeff n (L i j)‖ ≤ C*((n:ℝ)+1))
    (hB : ∀ i j n, ‖coeff n (B i j)‖ ≤ D)
include hA hL hB

theorem jetShiftGauge_bound (i j : Fin 2) (n : ℕ) :
    ‖coeff n ((A * L * B) i j)‖ ≤ D*C*D*((n:ℝ)+1) := by
  have hd := (norm_nonneg _).trans (hA i j 0)
  have hc : 0 ≤ C := by simpa using (norm_nonneg _).trans (hL i j 0)
  have hl : ∀ a b m, m ≤ n → ‖coeff m (L a b)‖ ≤ C*((n:ℝ)+1) :=
    fun a b m hm => (hL a b m).trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (Nat.cast_le.mpr hm) _) hc)
  have left := jetShiftGauge_mul A L n hd (by positivity : 0 ≤ C*((n:ℝ)+1))
    (fun a b m _ => hA a b m) hl
  exact (jetShiftGauge_mul (A*L) B n (by positivity : 0 ≤ D*(C*((n:ℝ)+1))) hd
    left (fun a b m _ => hB a b m) i j n le_rfl).trans_eq (by ring)

theorem jetShiftGauge_pos (i j : Fin 2) (n : ℕ) (hn : 0 < n) :
    ‖coeff n ((A * L * B) i j)‖ ≤ 2*D*C*D*(n:ℝ) := by
  have hd := (norm_nonneg _).trans (hA i j 0)
  have hc : 0 ≤ C := by simpa using (norm_nonneg _).trans (hL i j 0)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  refine (jetShiftGauge_bound A L B hA hL hB i j n).trans ?_
  calc
    _ ≤ D*C*D*((n:ℝ)+n) := mul_le_mul_of_nonneg_left (add_le_add_right hn' _) (by positivity)
    _ = _ := by ring

end Q484.CrystalFull
