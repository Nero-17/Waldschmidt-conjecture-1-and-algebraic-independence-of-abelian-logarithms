import Q484.Rank.D11Simple

namespace Q484.Rank
open scoped Classical

theorem d11_trace_span {K G I : Type*} [Field K] [Group G] [Fintype G]
    [MulAction G K] (S : Submodule K (I → K))
    (stable : ∀ g : G, ∀ x ∈ S, (fun i => g • x i) ∈ S)
    (mul : ∀ g : G, ∀ a b : K, g • (a * b) = (g • a) * (g • b))
    (add : ∀ g : G, ∀ f : G → K, g • (∑ h, f h) = ∑ h, g • f h)
    {J : Type*} [Fintype J] (b c : J → K)
    (dual : ∀ a : K, ∑ j, b j * (∑ g : G, g • (c j * a)) = a) :
    S = Submodule.span K {x : I → K | x ∈ S ∧ ∀ g : G, ∀ i, g • x i = x i} := by
  apply le_antisymm
  · intro x hx
    let y := fun j i => ∑ g : G, g • (c j * x i)
    have hy (j : J) : y j ∈ S := by
      have he : y j = ∑ g : G, (fun i => (g • c j) * (g • x i)) := by
        funext i
        simp only [y, Finset.sum_apply, mul]
      rw [he]
      exact S.sum_mem fun g _ => S.smul_mem (g • c j) (stable g x hx)
    have hfix (j : J) (g : G) (i : I) : g • y j i = y j i := by
      dsimp only [y]
      rw [add]
      simp only [← mul_smul]
      exact Equiv.sum_comp (Equiv.mulLeft g) (fun h => h • (c j * x i))
    have he : x = ∑ j, b j • y j := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, y]
      exact (dual (x i)).symm
    rw [he]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨hy j, hfix j⟩)
  · exact Submodule.span_le.mpr fun _ hx => hx.1

#print axioms d11_trace_span
end Q484.Rank

