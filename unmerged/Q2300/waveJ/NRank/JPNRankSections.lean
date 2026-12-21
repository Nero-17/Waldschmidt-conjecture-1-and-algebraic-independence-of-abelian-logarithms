import JMNRankSections
import JKSections

open scoped TensorProduct
namespace Q484.PositiveSection

theorem weightedPureExpansion {F B I : Type} [Field F] [Algebra F ℂ]
    [CommRing B] [Algebra F B] [Fintype I] (z : I → B) (M : ℕ)
    (w : (B →ₐ[F] ℂ) → ℂ)
    (hw : w ∈ AddSubgroup.closure (Set.range (fun p : B × ℂ =>
        fun x : B →ₐ[F] ℂ => chartEval x (p.1 ⊗ₜ[F] p.2) * frame z x ^ M))) :
    ∃ (J : Type) (_ : Fintype J) (p : J → B × ℂ), ∀ x,
      ∑ j, chartEval x ((p j).1 ⊗ₜ[F] (p j).2) * frame z x ^ M = w x := by
  obtain ⟨a,ha⟩ := (weightedChartImage z M w).mpr hw
  have split : ∃ (J : Type) (_ : Fintype J) (p : J → B × ℂ),
      ∑ j, (p j).1 ⊗ₜ[F] (p j).2 = a := by
    clear ha
    induction a using TensorProduct.inductionOn with
    | tmul b c => exact ⟨Unit,inferInstance,fun _ => (b,c),by simp⟩
    | add a b ha hb =>
      obtain ⟨J,hJ,p,hp⟩ := ha
      obtain ⟨K,hK,q,hq⟩ := hb
      letI : Fintype J := hJ
      letI : Fintype K := hK
      refine ⟨J ⊕ K,inferInstance,Sum.elim p q,?_⟩
      rw [Fintype.sum_sum_type]
      exact congrArg₂ (· + ·) hp hq
  obtain ⟨J,hJ,p,hp⟩ := split
  letI : Fintype J := hJ
  refine ⟨J,hJ,p,?_⟩
  intro x
  rw [← Finset.sum_mul, ← map_sum, hp, ha]

end Q484.PositiveSection
