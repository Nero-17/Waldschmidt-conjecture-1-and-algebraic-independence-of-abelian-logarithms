import JWAppSweep
import JTAppTail

namespace Q484.JAppHetero

variable {ι β γ Ω : Type} {α : ι → Type}
  [Fintype ι] [DecidableEq ι] [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
  [Fintype β] [Fintype γ] [Fintype Ω] [Nonempty Ω]

private theorem channelSum {P S : Type} [Fintype P] [Fintype S]
    (t : (Ω × P) × S × Bool × β × γ → ℝ) :
    (∑ r, t r ^ 2) =
      ∑ b : Bool, ∑ ω : Ω, ∑ p : P, ∑ σ : S, ∑ a : β, ∑ k : γ,
        t ((ω,p),σ,b,a,k) ^ 2 := by
  simp only [Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  exact Finset.sum_comm

private theorem channelTail {P S : Type} [Fintype P] [Fintype S]
    [Nonempty P] [Nonempty S] (n : ℕ) (l ε K : ℝ) (he : 0 < ε) (hk : 0 < K)
    (T : ℕ → (Ω × P) × S × Bool × β × γ → ℝ)
    (ht : ∀ j ∈ (Finset.range (n+1)).filter (fun j : ℕ => l * n < (j : ℝ)),
      (∑ r, T j r ^ 2) ≤
        (K * (ε ^ j * (1 + ε) ^ (n-j) * (n.choose j : ℝ))) ^ 2) :
    ∃ (ω : Ω) (p : P) (σ : S), ∀ (b : Bool) (a : β) (k : γ),
      (∑ j ∈ (Finset.range (n+1)).filter (fun j : ℕ => l * n < (j : ℝ)),
        T j ((ω,p),σ,b,a,k))^2 ≤
      (K * ((2 : ℝ) ^ (-l) * (1 + 3 * ε)) ^ n)^2 /
        ((Fintype.card (Ω × P) : ℝ) * Fintype.card S) := by
  obtain ⟨⟨ω,p⟩,σ,h⟩ := strict_joint_tail25 n l ε K he hk T ht
  refine ⟨ω,p,σ,?_⟩
  intro b a k
  exact le_trans (Finset.single_le_sum
    (f := fun r : Bool × β × γ =>
      (∑ j ∈ (Finset.range (n+1)).filter (fun j : ℕ => l * n < (j : ℝ)),
        T j ((ω,p),σ,r))^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ (b,a,k))) h

set_option maxHeartbeats 3000000 in
/-- Appendix B, lines 5173–5190. Each channel has its own incoming
tensor and node matrix, but both use the same earlier choices and signs. -/
theorem strict_two_channel_sweep
    (V : Bool → ℕ → β → ((i : ι) → α i) → ℝ)
    (U : Bool → ℕ → Ω → γ → ((i : ι) → α i) → ℝ)
    (n : ℕ) (l ε K : ℝ) (he : 0 < ε) (hk : 0 < K)
    (hb : ∀ j ∈ (Finset.range (n+1)).filter (fun j : ℕ => l * n < (j : ℝ)),
      (∑ b : Bool,
        ((∑ z, ∑ a, V b j a z ^ 2) / (Fintype.card ((i : ι) → α i) : ℝ)) *
        ((∑ ω, ∑ k, ∑ x, U b j ω k x ^ 2) / (Fintype.card Ω : ℝ))) ≤
        (K * (ε ^ j * (1 + ε) ^ (n-j) * (n.choose j : ℝ))) ^ 2 /
          ((Fintype.card (Ω × ((i : ι) → Equiv.Perm (α i))) : ℝ) *
           Fintype.card ((i : ι) → α i → Bool))) :
    ∃ (ω : Ω) (p : (i : ι) → Equiv.Perm (α i)) (σ : (i : ι) → α i → Bool),
      ∀ (b : Bool) (a : β) (k : γ),
      (∑ j ∈ (Finset.range (n+1)).filter (fun j : ℕ => l * n < (j : ℝ)),
        ∑ x, (wordSign σ x * V b j a (permWords p x)) * U b j ω k x)^2 ≤
        (K * ((2 : ℝ) ^ (-l) * (1 + 3 * ε)) ^ n)^2 /
          ((Fintype.card (Ω × ((i : ι) → Equiv.Perm (α i))) : ℝ) *
           Fintype.card ((i : ι) → α i → Bool)) := by
  let P := (i : ι) → Equiv.Perm (α i)
  let S := (i : ι) → α i → Bool
  letI : Nonempty P := ⟨fun _ => Equiv.refl _⟩
  letI : Nonempty S := ⟨fun _ _ => false⟩
  let T : ℕ → (Ω × P) × S × Bool × β × γ → ℝ :=
    fun j r => ∑ x, (wordSign r.2.1 x *
      V r.2.2.1 j r.2.2.2.1 (permWords r.1.2 x)) *
      U r.2.2.1 j r.1.1 r.2.2.2.2 x
  have ht : ∀ j ∈ (Finset.range (n+1)).filter (fun j : ℕ => l * n < (j : ℝ)),
      (∑ r, T j r ^ 2) ≤
        (K * (ε ^ j * (1 + ε) ^ (n-j) * (n.choose j : ℝ))) ^ 2 := by
    intro j hj
    have hd : 0 < (Fintype.card (Ω × P) : ℝ) * Fintype.card S := by positivity
    apply (div_le_div_iff_of_pos_right hd).mp
    refine le_trans ?_ (hb j hj)
    rw [channelSum (T j), Finset.sum_div]
    apply Finset.sum_le_sum
    intro b _
    have h := sweep_fresh_step (V b j) (U b j)
    rw [← Finset.sum_div, div_div] at h
    have hc : (Fintype.card (Ω × P) : ℝ) * Fintype.card S =
        (Fintype.card P : ℝ) * Fintype.card S * Fintype.card Ω := by
      rw [Fintype.card_prod, Nat.cast_mul]
      ring
    rw [hc]
    exact h.le
  exact channelTail n l ε K he hk T ht

end Q484.JAppHetero
