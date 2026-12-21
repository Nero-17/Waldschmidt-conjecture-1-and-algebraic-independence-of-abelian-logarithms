import JTreeIntegral

namespace Q484.IntegralFirst
open Finset Filter

theorem common_sample_rms {Ω ι : Type} [Fintype Ω] (s : Finset ι)
    (error : ι → Ω → ℝ) (bound : ι → ℝ)
    (hb : ∀ i ∈ s, 0 ≤ bound i)
    (hm : ∀ i ∈ s, (∑ ω, error i ω ^ 2) ≤
      (Fintype.card Ω : ℝ) * bound i ^ 2) :
    (∑ ω, (∑ i ∈ s, error i ω) ^ 2) ≤
      (Fintype.card Ω : ℝ) * (∑ i ∈ s, bound i) ^ 2 := by
  have pair (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
      (∑ ω, error i ω * error j ω) ≤
        (Fintype.card Ω : ℝ) * (bound i * bound j) := by
    have h := (Finset.sum_mul_sq_le_sq_mul_sq univ (error i) (error j)).trans
      (mul_le_mul (hm i hi) (hm j hj) (by positivity) (by positivity))
    have hpos := hb i hi
    have hpos' := hb j hj
    apply le_of_sq_le_sq _ (by positivity)
    exact h.trans_eq (by ring)
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun j hj => pair j hj i hi)

theorem eventual_node_choice {ε l A δ : ℝ} (he : 0 ≤ ε)
    (hl : Real.log (1 + 3 * ε) / Real.log 2 < l) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {Ω ι : Type} [Fintype Ω] [Nonempty Ω]
      (s : Finset ι) (error : ι → Ω → ℝ) (bound : ι → ℝ),
      (∀ i ∈ s, 0 ≤ bound i) →
      (∀ i ∈ s, (∑ ω, error i ω ^ 2) ≤ (Fintype.card Ω : ℝ) * bound i ^ 2) →
      (∑ i ∈ s, bound i) ≤ (2 : ℝ) ^ (A / 2) *
        ∑ j ∈ (range (n+1)).filter (fun j : ℕ => l * n < (j : ℝ)),
          ε^j * (1+ε)^(n-j) * (n.choose j : ℝ) →
      ∃ ω, |∑ i ∈ s, error i ω| < δ := by
  filter_upwards [eventual_signed_choice (A := A) he hl hd] with n hn
  intro Ω ι inst nonempty s error bound hb hm total
  apply hn (fun ω => ∑ i ∈ s, error i ω)
  exact (common_sample_rms s error bound hb hm).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg hb) total 2) (by positivity))

end Q484.IntegralFirst
