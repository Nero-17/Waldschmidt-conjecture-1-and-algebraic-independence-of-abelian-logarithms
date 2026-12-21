import JTree1606Sum
namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Q484.Perimeter Real
open scoped Classical

theorem completeCollapsed1616 {S : Type} [Fintype S] [Subsingleton S]
    (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    (p : S → ℝ × ℝ) (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ) :
    f.cost S p D V = 0 := by
  obtain ⟨T,ht,a,y,hy⟩ := hf
  rw [hy.value]
  by_cases hv : V = 0
  · rw [hv, ht.1.zero, mul_zero]
  rcases isEmpty_or_nonempty S with hS | hS
  · have he : y ∘ p = fun _ : S => y (0,0) := funext fun j => isEmptyElim j
    rw [he, ht.1.collapse S _ D V hv, mul_zero]
  · obtain ⟨i⟩ := hS
    have he : y ∘ p = fun _ : S => y (p i) := funext fun j =>
      congrArg (fun k => y (p k)) (Subsingleton.elim j i)
    rw [he, ht.1.collapse S _ D V hv, mul_zero]

theorem completeOrdinarySumAll1616 {S J : Type} [Fintype S]
    [Fintype J] (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    (p : S → ℝ × ℝ) {L M : ℝ} {U : Type} [Fintype U] (e : S ↪ U)
    (x : U → ℝ × ℝ) (he : ∀ i, x (e i) = p i) (tree : TreeSpan x Set.univ L) (hM : 0 ≤ M)
    (D : S → Type) [∀ i, Fintype (D i)] (V : J → (∀ i, D i) → ℂ)
    (bound : ∀ j, f.cost S p D (V j) ≤ M) :
    f.cost S p D (∑ j, V j) ≤ M + L * (log (Fintype.card J) / log 2) := by
  rcases isEmpty_or_nonempty J with hJ | hJ
  · obtain ⟨T,ht,a,y,hy⟩ := hf
    rw [Fintype.sum_empty,hy.value,ht.1.zero,mul_zero]
    simpa using hM
  rcases subsingleton_or_nontrivial S with hS | hS
  · rw [completeCollapsed1616 f hf p D _]
    have hc : 1 ≤ (Fintype.card J : ℝ) := by
      exact_mod_cast (show 1 ≤ Fintype.card J from Fintype.card_pos)
    exact add_nonneg hM (mul_nonneg tree.nonneg
      (div_nonneg (log_nonneg hc) (log_nonneg (by norm_num))))
  · exact completeOrdinarySum1606 f hf p e x he tree hM D V bound
end Q484.Unnumbered20
