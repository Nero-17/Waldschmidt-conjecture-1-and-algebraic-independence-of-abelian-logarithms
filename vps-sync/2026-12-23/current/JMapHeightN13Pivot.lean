import Q484.Stopping.Saturated
import Q484.Stopping.Distance
namespace Q484.OneEquation
open Q484.Stopping

theorem n13_pivot_saturated {κ : Type} [Fintype κ]
    (S : Set (κ → ℤ)) (h : κ → ℂ) (H : ℕ → ℤ) (ε : ℕ → ℝ)
    (j R : ℕ) (δ : ℝ) (hs : ∀ g ∈ S, integralForm ℂ g h = 0)
    (hb : ∀ g ∈ stageForms S h H ε j, ∀ a, (g a).natAbs ≤ R)
    (hδ : 0 ≤ δ) (he : ∀ l < j, ε l ≤ δ)
    (L : Submodule ℤ (κ → ℤ))
    (hL : ∀ x, x ∈ L ↔ ∀ f ∈ stageForms S h H ε j, ∑ k, f k * x k = 0)
    (τ : κ) (fixed : h τ = 1)
    (small : (Fintype.card κ : ℝ) * (((Fintype.card κ).factorial : ℝ) *
        ((R : ℝ)+1) ^ Fintype.card κ * δ) < 1) :
    (∃ v ∈ equationSpace ℂ (stageForms S h H ε j), v τ ≠ 0 ∧ ‖h - v‖ ≤
      (Fintype.card κ : ℝ) * (((Fintype.card κ).factorial : ℝ) *
        ((R : ℝ)+1) ^ Fintype.card κ * δ)) ∧
    ∃ n m : ℕ, n + m = Fintype.card κ ∧ ∃ b : Module.Basis (Fin m) ℤ L,
      (∀ i k, |(b i : κ → ℤ) k| ≤ (n.factorial : ℤ) * (R : ℤ)^n * m) ∧
      equationSpace ℚ (stageForms S h H ε j) = Submodule.span ℚ
        (Set.range fun i => fun k => ((b i : κ → ℤ) k : ℚ)) := by
  obtain ⟨v,hv,dist⟩ := stage_distance S h H ε j R δ hs hb hδ he
  obtain ⟨n,m,card,b,bound⟩ := saturatedBasis _ L R hL hb
  refine ⟨⟨v,hv,?_,dist⟩,n,m,card,b,bound,saturatedSpan _ L hL b⟩
  intro hz
  have bad := (norm_le_pi_norm (h - v) τ).trans_lt (dist.trans_lt small)
  simpa [Pi.sub_apply,fixed,hz] using bad
end Q484.OneEquation
