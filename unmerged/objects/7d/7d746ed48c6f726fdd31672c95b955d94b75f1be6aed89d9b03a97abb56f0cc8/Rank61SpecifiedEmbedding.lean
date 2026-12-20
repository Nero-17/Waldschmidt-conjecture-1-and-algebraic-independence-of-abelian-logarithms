import Q484.HeightFull.RankStopActualSectionPlace
namespace Q484.HeightFull
open Q484.Height Q484.CompareFull.Split Q484.Upper Q484.Division NumberField IsDedekindDomain
theorem rank61SpecifiedEmbedding {F J L V : Type} [Field F] [NumberField F]
    [Field J] [Algebra F J] [Algebra.IsAlgebraic F J]
    [NormedField L] [IsUltrametricDist L] [IsAlgClosed L]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (place : V → Ideal (𝓞 F)) (v : V) (ρ : F →+* L)
    (hv : markedPlace ρ = place v)
    (σ : V → J →+* L)
    (hs : ∀ w, markedPlace ((σ w).comp (algebraMap F J)) = place w)
    (base : V → (J →+* L) → Prop) (hb : ∀ w, base w (σ w))
    (atρ : ∀ τ : J →+* L, τ.comp (algebraMap F J) = ρ → base v τ) :
    ∃ τ : V → J →+* L, (∀ w, markedPlace ((τ w).comp (algebraMap F J)) = place w) ∧
      (∀ w, base w (τ w)) ∧ (τ v).comp (algebraMap F J) = ρ ∧
      ∀ w, w ≠ v → τ w = σ w := by
  classical
  obtain ⟨_,_,_,j,hj,_⟩ := rankStopActualSectionPlace (K:=J) p ρ
  refine ⟨Function.update σ v j, ?_, ?_, by rw [Function.update_self]; exact hj, fun w hw => Function.update_of_ne hw _ _⟩
  · intro w
    by_cases h : w = v
    · subst w
      simpa only [Function.update_self,hj] using hv
    · rw [Function.update_of_ne h]
      exact hs w
  · intro w
    by_cases h : w = v
    · subst w
      rw [Function.update_self]
      exact atρ j hj
    · rw [Function.update_of_ne h]
      exact hb w
#print axioms rank61SpecifiedEmbedding
end Q484.HeightFull

