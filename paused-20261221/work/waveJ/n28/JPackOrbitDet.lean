import JActualNextPairing
import JPackN22

namespace Q484.N22Disk
open Filter Topology
variable {K : Type*} [NormedField K]

theorem orbit_transport_det (P F : K → Matrix (Fin 2) (Fin 2) K)
    (hp : ContinuousAt P 0) (h0 : P 0 = 1)
    {z : K} (hz : ‖z‖ < 1) {q : ℕ} (hq : 1 < q)
    (hF : ∀ t : K, ‖t‖ < 1 →
      F t 0 0 * F t 1 1 - F t 1 0 * F t 0 1 = (q : K))
    (hn : (q : K) ≠ 0)
    (he : ∀ t : K, ‖t‖ < 1 → F t * P t = P (t ^ q) * F 0) :
    (P z).det = 1 ∧ ((P z)⁻¹).det = 1 := by
  have heq : Tendsto (fun n : ℕ => q ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hq
  have hz0 : Tendsto (fun n : ℕ => z ^ (q ^ n)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hz).comp heq
  have ht : Tendsto (fun n : ℕ => P (z ^ (q ^ n))) atTop (𝓝 1) := by
    simpa only [h0, Function.comp_def] using hp.tendsto.comp hz0
  have hpow (n : ℕ) : ‖z ^ (q ^ n)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz (by positivity)
  have h := Q484.N22.transport_of_column_pairing (fun n => P (z ^ (q ^ n)))
    (fun n => F (z ^ (q ^ n))) (F 0) (q : K) hn (hF 0 (by simp))
    (fun n => hF _ (hpow n)) (fun n => by rw [he _ (hpow n), pow_succ q n, pow_mul]) ht
  simpa using h

end Q484.N22Disk
