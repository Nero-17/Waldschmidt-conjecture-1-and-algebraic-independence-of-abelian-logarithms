import Q484.JointCrystal.Entry75JinPureCosts
import Q484.Local.CoefficientHeight
namespace Q484.HeightGrid
open Q484 Q484.Local Q484.Division Q484.Crystal NumberField
variable {F I S Atom Term : Type} [Field F] [NumberField F]
    {d J : ℕ}

theorem chosenJinEnvelopeToPure
    (support : S → (Fin d → ℕ) → Finset Term)
    (coeff : S → (Fin d → ℕ) → Term → F)
    (words : S → (Fin d → ℕ) → Term → List Atom)
    (pure : I → Atom → F) (H : ℝ)
    (henv : ∀ i, jointEnvelope (K := F) (fun z => ∃ a, pure i a = z) H) :
    ∀ i, ∃ (f : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ),
      (∀ v, 0 ≤ f v) ∧ (∀ v, 0 ≤ a v) ∧
      (∀ v : FinitePlace F,
        jinPureBounds support coeff words (pure i) J v (Real.exp (f v)) false) ∧
      (∀ v : InfinitePlace F,
        jinPureBounds support coeff words (pure i) J
          (fun z => ‖v.embedding z‖) (Real.exp (a v)) true) ∧
      ∀ s, coefficientCost s f a ≤ H := by
  intro i
  obtain ⟨f,a,hf,ha,hfin,hinf,hcost⟩ := henv i
  refine ⟨f,a,hf,ha,?_,?_,hcost⟩
  · intro v
    exact ⟨0,1,0,by norm_num,by norm_num,hfin v,
      fun u k hk => ⟨fun t ht => ⟨by simpa using hfin v _ ⟨t,ht,rfl⟩,by simp⟩,
        by simp⟩⟩
  · intro v
    exact ⟨0,1,0,by norm_num,by norm_num,hinf v,
      fun u k hk => ⟨fun t ht => ⟨by simpa using hinf v _ ⟨t,ht,rfl⟩,by simp⟩,
        by simp⟩⟩
#print axioms chosenJinEnvelopeToPure
end Q484.HeightGrid


