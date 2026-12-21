import JPackOrbitDet
namespace Q484.N22Disk
open Filter Topology
variable {K : Type*} [NormedField K]

def orbitProduct (F : K → Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z : K) :
    ℕ → Matrix (Fin 2) (Fin 2) K
  | 0 => 1
  | n + 1 => F (z ^ (q ^ n)) * orbitProduct F q z n

theorem orbitProduct_normalized
    (F H : K → Matrix (Fin 2) (Fin 2) K)
    {q : ℕ} (hq : 1 < q)
    (h : ∀ t : K, ‖t‖ < 1 → F t * H t = H (t ^ q) * F 0)
    (hp : ContinuousAt H 0) (h0 : H 0 = 1)
    (hunit : IsUnit (F 0).det)
    {z : K} (hz : ‖z‖ < 1) :
    Tendsto (fun n : ℕ => orbitProduct F q z n * H z * ((F 0)⁻¹) ^ n)
      atTop (𝓝 1) := by
  have he (n : ℕ) : orbitProduct F q z n * H z * ((F 0)⁻¹) ^ n =
      H (z ^ (q ^ n)) := by
    induction n with
    | zero => simp [orbitProduct]
    | succ n ih =>
      have ht : ‖z ^ (q ^ n)‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hz (by positivity)
      rw [orbitProduct,pow_succ ((F 0)⁻¹),mul_assoc (F _),← mul_assoc,
        mul_assoc (F _),ih,h _ ht,mul_assoc,Matrix.mul_nonsing_inv _ hunit,
        mul_one,pow_succ q n,pow_mul]
  simp only [he]
  have hexp : Tendsto (fun n : ℕ => q ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hq
  have hz0 : Tendsto (fun n : ℕ => z ^ (q ^ n)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hz).comp hexp
  simpa only [h0,Function.comp_def] using hp.tendsto.comp hz0

end Q484.N22Disk
