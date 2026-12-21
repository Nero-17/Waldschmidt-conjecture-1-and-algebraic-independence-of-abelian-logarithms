import Q484.TraceFull.Conclusion

namespace Q484.TraceFull
open NumberField Q484.Upper Q484.Criterion Q484.Quant Q484.Spectral Q484.Tensor
open scoped NumberField Classical

variable {F U V L : Type} [Field F] [NumberField F] [Fintype U] [Fintype V]
  [DecidableEq U] [DecidableEq V] [Fintype L] {Z : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {q t : ℕ} {places : Finset (Ideal (𝓞 F))}
  {P R B C u a₀ : ℝ} {good : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Prop}
  {coord : U → V → Z →L[ℂ] ℂ}
  {Y Y' : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Z}
  {reference : ((Fin t → U) × (Fin t → V)) → ℝ}

theorem TraceConclusion.agreeOnGood
    (h : TraceConclusion q t places P R B C u a₀ good coord Y reference)
    (agree : ∀ v ∈ places, ∀ i σ, good v i σ → Y v i σ = Y' v i σ) :
    TraceConclusion q t places P R B C u a₀ good coord Y' reference := by
  obtain ⟨lift, G, bound, divisible, err⟩ := h
  refine ⟨lift, G, bound, divisible, fun rounded => ?_⟩
  have sums :
      (∑ v ∈ places, ∑ i : L, ∑ σ ∈ Finset.univ.filter (good v i),
        σ (lift v i) • sampleTensorFrob coord t (Y v i σ)) =
      (∑ v ∈ places, ∑ i : L, ∑ σ ∈ Finset.univ.filter (good v i),
        σ (lift v i) • sampleTensorFrob coord t (Y' v i σ)) := by
    refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun σ hσ => ?_
    rw [agree v hv i σ (Finset.mem_filter.mp hσ).2]
  rw [← sums]
  exact err rounded

theorem traceConclusion_zeroOffGood_iff :
    TraceConclusion q t places P R B C u a₀ good coord
      (fun v i σ => if v ∈ places ∧ good v i σ then Y v i σ else 0) reference ↔
    TraceConclusion q t places P R B C u a₀ good coord Y reference := by
  constructor
  · intro h
    apply h.agreeOnGood
    intro v hv i σ hσ
    simp only [if_pos (And.intro hv hσ)]
  · intro h
    apply h.agreeOnGood
    intro v hv i σ hσ
    simp only [if_pos (And.intro hv hσ)]

#print axioms TraceConclusion.agreeOnGood
#print axioms traceConclusion_zeroOffGood_iff
end Q484.TraceFull
