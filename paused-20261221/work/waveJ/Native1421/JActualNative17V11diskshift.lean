import Mathlib
namespace Q484.Native1421
open Filter Topology
variable {K I J : Type*} [NormedField K] [IsUltrametricDist K] [Fintype I] [Fintype J]

private theorem diskDivisibleShift {p s m N : ℕ} {R : ℝ} {z : K}
    (hN : ‖(N : K)‖ = 1) (hs : ‖(p : K)‖ ^ s * ‖z‖ < R)
    (hm : p ^ s ∣ m) (a k : ℕ) :
    ‖k • ((m : K) * ((a : K) / (N : K)) * z)‖ < R := by
  obtain ⟨t, rfl⟩ := hm
  rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, norm_mul,
    norm_mul, norm_mul, norm_mul, norm_pow, norm_div, hN, div_one]
  have hb (i : ℕ) : ‖(i : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K i
  calc
    _ ≤ 1 * ((‖(p : K)‖ ^ s * 1) * 1 * ‖z‖) := by
      apply mul_le_mul (hb k) _ (by positivity) (by norm_num)
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply mul_le_mul _ (hb a) (norm_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left (hb t) (by positivity)
    _ = ‖(p : K)‖ ^ s * ‖z‖ := by ring
    _ < R := hs

theorem uniformDiskShift (p N : ℕ) (l : I → K) (g : I → J → K) (R : ℝ)
    (hp : ‖(p : K)‖ < 1) (hN : ‖(N : K)‖ = 1) (hR : 0 < R) :
    ∃ s : ℕ, ∀ m : ℕ, p ^ s ∣ m → ∀ a k : ℕ,
      (∀ i : I, ‖k • ((m : K) * ((a : K) / (N : K)) * l i)‖ < R) ∧
      (∀ i : I, ∀ j : J, ‖k • ((m : K) * ((a : K) / (N : K)) * g i j)‖ < R) := by
  have hpow : Tendsto (fun s : ℕ => ‖(p : K)‖ ^ s) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp
  have hz (z : K) : ∀ᶠ s : ℕ in atTop, ‖(p : K)‖ ^ s * ‖z‖ < R := by
    have ht : Tendsto (fun s : ℕ => ‖(p : K)‖ ^ s * ‖z‖) atTop (𝓝 (0 : ℝ)) := by
      simpa only [zero_mul] using hpow.mul_const ‖z‖
    exact ht.eventually (gt_mem_nhds hR)
  have hl : ∀ᶠ s : ℕ in atTop, ∀ i : I, ‖(p : K)‖ ^ s * ‖l i‖ < R :=
    Filter.eventually_all.mpr (fun i => hz (l i))
  have hg : ∀ᶠ s : ℕ in atTop, ∀ i : I, ∀ j : J,
        ‖(p : K)‖ ^ s * ‖g i j‖ < R :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j => hz (g i j)))
  obtain ⟨s, hls, hgs⟩ := (hl.and hg).exists
  refine ⟨s, ?_⟩
  intro m hm a k
  exact ⟨fun i => diskDivisibleShift hN (hls i) hm a k,
    fun i j => diskDivisibleShift hN (hgs i j) hm a k⟩

#print axioms uniformDiskShift
end Q484.Native1421
