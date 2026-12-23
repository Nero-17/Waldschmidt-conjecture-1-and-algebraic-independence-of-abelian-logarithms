import N50_Expand
import N50_Slack

namespace Q484.Spectral
open Finset Filter
open scoped Classical

theorem n50_divisible {ι : Type*} (s : Finset ι) (c : ι → ℤ)
    (n b q : ℕ) (hq : 0 < q) (l u : ℝ) (hu : (b:ℝ) / (b + (q:ℝ)) < u)
    (Y E Z G : ι → Fin n → ℝ)
    (split : ∀ i ∈ s, ∀ j, Y i j - E i j = Z i j + G i j)
    (he : ∀ i ∈ s, ∀ j, ∃ a : ℤ, E i j = (a : ℝ) / 2 ^ b)
    (hz : ∀ i ∈ s, ∀ j, ∃ a : ℤ, Z i j = (a : ℝ) / 2 ^ b)
    (hg : ∀ i ∈ s, ∀ j, ∃ a : ℤ, G i j = 2 ^ q * (a : ℝ)) :
    let d := u * q - (1-u) * b
    0 < d ∧ (0 < n → 0 < ⌈d * n⌉₊) ∧
    (∀ C : ℝ, ∀ᶠ R : ℕ in atTop, ∀ N : ℕ,
      C * N ≤ (⌈d * ((R*N : ℕ) : ℝ)⌉₊ : ℝ)) ∧
    (∃ a z : ℤ,
      (∑ i ∈ s, (c i : ℝ) * sweepGTail l u (E i) (Z i) (G i)) =
        2 ^ ⌈d * n⌉₊ * (a : ℝ) ∧
      (∑ i ∈ s, (c i : ℝ) * sweepETail l (E i) (Z i) (G i)) =
        (z : ℝ) / 2 ^ (b*n) ∧
      (∑ i ∈ s, (c i : ℝ) * ∏ j, Y i j) =
        (∑ i ∈ s, (c i : ℝ) * sweepKept l u (E i) (Z i) (G i)) +
          2 ^ ⌈d * n⌉₊ * (a : ℝ) + (z : ℝ) / 2 ^ (b*n)) := by
  intro d
  have hd : 0 < d := by
    unfold d
    have h := (div_lt_iff₀ (by positivity : (0:ℝ) < b + (q:ℝ))).mp hu
    linarith
  refine ⟨hd, fun hn => Nat.ceil_pos.mpr (by positivity), ?_, ?_⟩
  · intro C
    have ht : Tendsto (fun R : ℕ => (R:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (eventually_ge_atTop (C / d))] with R hR
    intro N
    apply le_trans _ (Nat.le_ceil _)
    rw [Nat.cast_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀' hd).mp hR) (Nat.cast_nonneg N)
  · obtain ⟨h, ⟨a,ha⟩, ⟨z,hz0⟩⟩ := sweep_expansion s c E Z G l u b q hd.le he hz hg
    refine ⟨a,z,ha,hz0,?_⟩
    unfold d
    rw [← ha, ← hz0, ← h]
    refine sum_congr rfl fun i hi => congrArg (fun v : ℝ => (c i:ℝ) * v) ?_
    refine prod_congr rfl fun j _ => ?_
    linarith [split i hi j]
end Q484.Spectral
