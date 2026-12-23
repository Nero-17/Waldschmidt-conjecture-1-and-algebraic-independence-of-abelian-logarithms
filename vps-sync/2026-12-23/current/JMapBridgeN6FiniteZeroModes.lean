import JMapBridgeN6CoreEigenEnergy
import JMapBridgeN6EigenAdjointModes
import JMapBridgeN6AdjointSpanModes

namespace Q484.PackSeven
open Filter Q484.Projection
open scoped InnerProductSpace

/- N6Kodaira: specialize D,A to Dc,Ac in n6CompactSmoothingOperator.
Supply the actual spectral basis and smooth lifts, eigen-equations and
divergence. Use the index witnesses to choose sections and prove basisRep
for those same zero modes. Supply closed and dense from this result. -/
theorem n6FiniteZeroModes {I E H U : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (D A : I → E →ₗ[ℝ] E)
    (ιH : PiLp 2 (fun _ : I => E) →ₗᵢ[ℝ] H)
    (ιU : E →ₗᵢ[ℝ] U)
    (adj : ∀ i (u v : E), ⟪D i u, v⟫_ℝ = ⟪u, A i v⟫_ℝ)
    (denseU : DenseRange ιU)
    (b : HilbertBasis ℕ ℝ U) (e : ℕ → E) (lam : ℕ → ℝ)
    (he : ∀ n, ιU (e n) = b n)
    (eigen : ∀ n, (∑ i, A i (D i (e n))) = lam n • e n)
    (growth : Tendsto lam atTop atTop) :
    ∃ (count : ℕ) (wCore : Fin count → E),
      (∀ i, ∃ n, lam n = 0 ∧ wCore i = e n) ∧
      (∀ j i, D j (wCore i) = 0) ∧
      let L := Submodule.span ℝ (Set.range fun i => ιU (wCore i))
      let V := Submodule.span ℝ (Set.range fun p : I × E => ιU (A p.1 p.2))
      ((Lᗮ : Set U) ⊆ closure (V : Set U)) ∧ V ≤ Lᗮ := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.1 (growth.eventually (eventually_gt_atTop (0 : ℝ)))
  let Z := {n : ℕ | lam n = 0}
  have finite : Z.Finite := by
    apply (Set.finite_Iio N).subset
    intro n hn
    exact lt_of_not_ge fun h => (hN n h).ne' hn
  letI : Fintype Z := finite.fintype
  let q := (Fintype.equivFin Z).symm
  let w := fun i => e (q i).val
  have energy := n6CoreEigenEnergy D A ιH ιU adj b e lam he eigen
  have closed : ∀ j i, D j (w i) = 0 :=
    fun j i => energy.2.2.1 (q i).val (q i).property j
  have zeroMode : ∀ n, lam n = 0 →
      b n ∈ Submodule.span ℝ (Set.range fun i => ιU (w i)) := by
    intro n hn
    obtain ⟨i, hi⟩ := q.surjective ⟨n,hn⟩
    apply Submodule.subset_span
    refine ⟨i, ?_⟩
    change ιU (e (q i).val) = b n
    rw [hi]
    exact he n
  have modes := n6EigenAdjointModes D A ιU _ w b e lam he eigen zeroMode
  have result := n6AdjointSpanModes D A ιU adj w closed denseU modes.1
  exact ⟨_,w,fun i => ⟨(q i).val,(q i).property,rfl⟩,closed,result.2,result.1⟩

#print axioms n6FiniteZeroModes
end Q484.PackSeven
