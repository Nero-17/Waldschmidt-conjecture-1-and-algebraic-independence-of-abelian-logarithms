import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Orthogonal

namespace Q484.PackSeven
open Filter
open scoped InnerProductSpace

/- N6Kodaira 在 N6CompactSmoothingOperator 的 dense 参数处使用
(n6EigenAdjointModes Dc Ac ιU count wCore b e lam liftMode spectral zeroMode).2。
仍需在同一实际核心构造实 Hilbert 谱基 b 及光滑提升 e，验证谱关系 spectral，
并由真实截面族判定零模 zeroMode。有限维逼近与正则性须另证。 -/
theorem n6EigenAdjointModes {I E U : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (D A : I → E →ₗ[ℝ] E) (ιU : E →ₗᵢ[ℝ] U)
    (count : ℕ) (wCore : Fin count → E)
    (b : HilbertBasis ℕ ℝ U) (e : ℕ → E) (lam : ℕ → ℝ)
    (liftMode : ∀ n, ιU (e n) = b n)
    (spectral : ∀ n, (∑ i, A i (D i (e n))) = lam n • e n)
    (zeroMode : ∀ n, lam n = 0 →
      b n ∈ Submodule.span ℝ (Set.range fun i => ιU (wCore i))) :
    let L := Submodule.span ℝ (Set.range fun i => ιU (wCore i))
    let V := Submodule.span ℝ (Set.range fun p : I × E => ιU (A p.1 p.2))
    (∀ u : E, ιU u ∈ closure ((L ⊔ V : Submodule ℝ U) : Set U)) ∧
    (Lᗮ : Set U) ⊆ closure (V : Set U) := by
  intro L V
  have mode (n : ℕ) (hn : lam n ≠ 0) : b n ∈ V := by
    have hs : (∑ i, ιU (A i (D i (e n)))) ∈ V := by
      refine V.sum_mem ?_
      intro i _
      unfold V
      exact Submodule.subset_span ⟨(i,D i (e n)),rfl⟩
    rw [← map_sum, spectral, map_smul, liftMode] at hs
    simpa only [inv_smul_smul₀ hn] using V.smul_mem (lam n)⁻¹ hs
  constructor
  · intro u
    refine mem_closure_of_tendsto (b.hasSum_repr (ιU u)) (Eventually.of_forall ?_)
    intro s
    refine (L ⊔ V : Submodule ℝ U).sum_mem ?_
    intro n _
    refine (L ⊔ V : Submodule ℝ U).smul_mem _ ?_
    by_cases hn : lam n = 0
    · exact (show L ≤ L ⊔ V from le_sup_left) (zeroMode n hn)
    · exact (show V ≤ L ⊔ V from le_sup_right) (mode n hn)
  · intro x hx
    refine mem_closure_of_tendsto (b.hasSum_repr x) (Eventually.of_forall ?_)
    intro s
    refine V.sum_mem ?_
    intro n _
    by_cases hn : lam n = 0
    · have ho : ⟪b n,x⟫_ℝ = 0 := (L.mem_orthogonal x).mp hx _ (zeroMode n hn)
      rw [b.repr_apply_apply, ho, zero_smul]
      exact V.zero_mem
    · exact V.smul_mem _ (mode n hn)

#print axioms n6EigenAdjointModes
end Q484.PackSeven
