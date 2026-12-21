import JActualAppNetworkSum
import JTAppTail

namespace Q484.JAppHetero
open Real

theorem simultaneousDiscardedErrors {J P S I : Type} [Fintype P] [Fintype S]
    [Nonempty P] [Nonempty S] [Fintype J] (n b q : ℕ) (l u ε K : ℝ)
    (he : 0 < ε) (hk : 0 < K) (huq : 0 ≤ u * q - (1-u) * b)
    (x : ℕ → P × S × J → ℝ)
    (hx : ∀ j ∈ (Finset.range (n+1)).filter (fun j : ℕ => l * n < (j : ℝ)),
      ∑ z, x j z ^ 2 ≤ (K * (ε ^ j * (1 + ε) ^ (n-j) * (n.choose j : ℝ))) ^ 2)
    (s : Finset I) (j : I → ℕ) (c z g : P → S → J → I → ℤ)
    (hj : ∀ i ∈ s, j i ≤ n) (hu : ∀ i ∈ s, u * n < (j i : ℝ)) :
    ∃ (p : P) (σ : S) (a : J → ℤ), ∀ r : J,
      (∑ k ∈ (Finset.range (n+1)).filter (fun k : ℕ => l * n < (k : ℝ)),
        x k (p,σ,r)) ^ 2 ≤ (K * ((2 : ℝ) ^ (-l) * (1 + 3 * ε)) ^ n) ^ 2 /
        ((Fintype.card P : ℝ) * Fintype.card S) ∧
      (∑ i ∈ s, (c p σ r i : ℝ) * (((2 : ℝ)^q * g p σ r i)^(j i) *
        ((z p σ r i : ℝ) / 2^b)^(n-j i))) =
        2 ^ ⌈(u * q - (1-u) * b) * n⌉₊ * (a r : ℝ) := by
  classical
  obtain ⟨p,σ,hsmall⟩ := strict_joint_tail25 n l ε K he hk x hx
  have divs := fun r : J => (discardedNetworkSum (A := 0) (l := l)
    (R := -((n:ℝ) * (logb 2 (1 + 3 * ε) - l))) n b q huq he.le
    (by simp) s j (c p σ r) (z p σ r) (g p σ r) hj hu).2
  choose a ha using divs
  refine ⟨p,σ,a,fun r => ⟨?_,ha r⟩⟩
  exact (Finset.single_le_sum
    (f := fun t : J => (∑ k ∈ (Finset.range (n+1)).filter
      (fun k : ℕ => l * n < (k : ℝ)), x k (p,σ,t)) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ r)).trans hsmall

end Q484.JAppHetero
