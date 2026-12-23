import JMapBridgeN6CreationCommute
import JMapBridgeN6CreationSymmetricCoefficients
import JMapBridgeN6CreationCurvature

namespace Q484.PackSeven
open scoped InnerProductSpace

/- N6Kodaira, TeX 854. At n6BlockHarmonicJet use the two projections for
comm and curvature with D = Dc, A = Ac, c = K₀ and the same level M.
The geometric core must supply adj, the scalar commutator rel, the column
bound dom, the annihilated subspace B and density of its creation words.
The embeddings, stable blocks and section data remain separate inputs. -/
theorem n6CreationBKInputs {I E : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D A : I → E →ₗ[ℝ] E) (G : I → I → ℝ) (c : ℝ) (M : ℕ)
    (adj : ∀ i (u v : E), ⟪D i u, v⟫_ℝ = ⟪u, A i v⟫_ℝ)
    (B : Submodule ℝ E) (kill : ∀ i x, x ∈ B → D i x = 0)
    (dense : Dense (Submodule.span ℝ (Set.range fun p : List I × ↥B =>
      p.1.foldr (fun i x => A i x) p.2.val) : Set E))
    (rel : ∀ j i (x : E), D j (A i x) = A i (D j x) + G j i • x)
    (dom : ∀ i, c * (M : ℝ) + ∑ j ∈ Finset.univ.erase i, |G j i| ≤ G i i) :
    (∀ i j u, D i (D j u) = D j (D i u)) ∧
    (∀ y : I → E, c * (M : ℝ) * (∑ i, ‖y i‖ ^ 2) ≤
      ∑ i, ∑ j, ⟪D j (A i (y i)) - A i (D j (y i)), y j⟫_ℝ) := by
  refine ⟨Q484.Projection.n6CreationCommute D A G adj rel B kill dense, ?_⟩
  obtain ⟨H, symmH, relH, domH⟩ :=
    n6CreationSymmetricReplacement D A G adj rel c M dom
  exact n6CreationCurvature D A H c M relH symmH domH

#print axioms n6CreationBKInputs
end Q484.PackSeven
