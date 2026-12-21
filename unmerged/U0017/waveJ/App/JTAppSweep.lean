import JQAppEnergy
import JSAppEnergy

namespace Q484.JAppHetero

variable {ι β γ Ω I : Type} {α : ι → Type}
  [Fintype ι] [DecidableEq ι] [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
  [Fintype β] [Fintype γ] [Fintype Ω] [Nonempty Ω]

/-- Appendix B, lines 5164–5185. Earlier choices and the fresh signed
permutation are fixed once for the sum over all discarded patterns. -/
theorem sweep_joint_patterns (s : Finset I)
    (V : I → β → ((i : ι) → α i) → ℝ)
    (U : I → Ω → γ → ((i : ι) → α i) → ℝ)
    (A : I → ℝ) (ha : ∀ i ∈ s, 0 < A i)
    (hb : ∀ i ∈ s,
      ((∑ z, ∑ j, V i j z ^ 2) / (Fintype.card ((k : ι) → α k) : ℝ)) *
      ((∑ ω, ∑ k, ∑ x, U i ω k x ^ 2) / (Fintype.card Ω : ℝ)) ≤
      A i ^ 2 / ((Fintype.card (Ω × ((k : ι) → Equiv.Perm (α k))) : ℝ) *
        Fintype.card ((k : ι) → α k → Bool))) :
    ∃ (ω : Ω) (p : (k : ι) → Equiv.Perm (α k)) (σ : (k : ι) → α k → Bool),
      (∑ j : β, ∑ k : γ, (∑ i ∈ s, ∑ x,
        (wordSign σ x * V i j (permWords p x)) * U i ω k x)^2) ≤
      (∑ i ∈ s, A i)^2 / ((Fintype.card (Ω × ((k : ι) → Equiv.Perm (α k))) : ℝ) *
        Fintype.card ((k : ι) → α k → Bool)) := by
  let P := (k : ι) → Equiv.Perm (α k)
  let S := (k : ι) → α k → Bool
  letI : Nonempty P := ⟨fun _ => Equiv.refl _⟩
  letI : Nonempty S := ⟨fun _ _ => false⟩
  let T : I → (Ω × P) × S × β × γ → ℝ :=
    fun i r => ∑ x, (wordSign r.2.1 x * V i r.2.2.1 (permWords r.1.2 x)) *
      U i r.1.1 r.2.2.2 x
  have ht : ∀ i ∈ s, (∑ r, T i r ^ 2) ≤ A i ^ 2 := by
    intro i hi
    have h := (sweep_fresh_step (V i) (U i)).le.trans (hb i hi)
    rw [← Finset.sum_div, div_div] at h
    have hd : 0 < (Fintype.card P : ℝ) * Fintype.card S * Fintype.card Ω := by
      positivity
    have he : (Fintype.card (Ω × P) : ℝ) * Fintype.card S =
        (Fintype.card P : ℝ) * Fintype.card S * Fintype.card Ω := by
      rw [Fintype.card_prod, Nat.cast_mul]
      ring
    rw [he] at h
    have heq := (div_le_div_iff_of_pos_right hd).mp h
    simpa only [T, Fintype.sum_prod_type] using heq
  obtain ⟨⟨ω,p⟩,σ,h⟩ := joint_tail_sample25 s T A ha ht
  refine ⟨ω,p,σ,?_⟩
  simpa only [T, Fintype.sum_prod_type] using h

end Q484.JAppHetero
