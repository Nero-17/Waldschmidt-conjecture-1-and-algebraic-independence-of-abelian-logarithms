import Q484.Stopping.VectorDetect

namespace Q484.OneEquation
open MvPolynomial Filter Q484.Stopping

theorem n13_fixed_integral_detection {σ V ι α : Type*} [Finite σ]
    [AddCommGroup V] [Module ℂ V] [Fintype ι]
    (D : MvPolynomial σ ℂ) (hD : D ≠ 0) (k degT : ℕ)
    (p : ι → MvPolynomial σ ℂ) (hp : ∀ i, (p i).totalDegree ≤ k * degT)
    (T : ι → V →ₗ[ℂ] V) :
    ∃ s : Finset (σ → ℤ),
      (∀ b ∈ s, eval (fun j => (b j : ℂ)) D ≠ 0) ∧
      (∀ q : MvPolynomial σ ℂ, q.totalDegree ≤ k * degT →
        (∀ b ∈ s, eval (fun j => (b j : ℂ)) q = 0) → q = 0) ∧
      ∀ (l : Filter α) (W : α → Submodule ℂ V),
        (∃ᶠ n in l, ∃ v ∈ W n, ∃ x : σ → ℂ, (∑ i, eval x (p i) • T i v) ∉ W n) →
        ∃ b ∈ s, eval (fun j => (b j : ℂ)) D ≠ 0 ∧
          ∃ᶠ n in l, ∃ v ∈ W n,
            (∑ i, eval (fun j => (b j : ℂ)) (p i) • T i v) ∉ W n := by
  classical
  obtain ⟨s,hs,hscalar⟩ := finite_integral_tests D hD (k * degT)
  obtain ⟨u,hu,hmove⟩ := finite_integral_invariance_tests D hD (k * degT) p hp T
  refine ⟨s ∪ u,?_,?_,?_⟩
  · intro b hb
    exact (Finset.mem_union.mp hb).elim (hs b) (hu b)
  · intro q hq hz
    exact hscalar q hq (fun b hb => hz b (Finset.mem_union.mpr (.inl hb)))
  · intro l W h
    have hf : ∃ᶠ n in l, ∃ b : ↥u, ∃ v ∈ W n,
        (∑ i, eval (fun j => (b.val j : ℂ)) (p i) • T i v) ∉ W n := by
      apply h.mono
      rintro n ⟨v,hv,x,hx⟩
      obtain ⟨b,hb,he⟩ := hmove (W n) v x hx
      exact ⟨⟨b,hb⟩,v,hv,he⟩
    obtain ⟨b,hb⟩ := Filter.frequently_exists.mp hf
    exact ⟨b.val,Finset.mem_union.mpr (.inr b.property),hu _ b.property,hb⟩
end Q484.OneEquation
