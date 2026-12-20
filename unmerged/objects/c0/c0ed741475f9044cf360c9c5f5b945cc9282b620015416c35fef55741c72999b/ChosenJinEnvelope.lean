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
    (henv : ∀ i, jointEnvelope (K := F) (fun z => ∃ a, pure i a = z) H)
    (r : ℕ)
    (hlen : ∀ u k, (∑ j, k j) ≤ J → ∀ t ∈ support u k, (words u k t).length ≤ r)
    (hcoef : ∀ i v u k, (∑ j, k j) ≤ J → ∀ t ∈ support u k,
      v (coeff u k t) ≤ Real.exp (f i v)) :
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
    exact ⟨r,Real.exp (f v),Real.exp (f v),by positivity,by positivity,
      hfin v,fun u k hk => ⟨fun t ht => ⟨hcoef i v u k hk t ht,hlen u k hk t ht⟩,
        by simp⟩⟩
  · intro v
    exact ⟨r,Real.exp (a v),Real.exp (a v),by positivity,by positivity,
      hinf v,fun u k hk => ⟨fun t ht => ⟨by
          exact le_trans (by simpa using hcoef i (Classical.choice inferInstance) u k hk t ht)
            (by positivity),hlen u k hk t ht⟩,by simp⟩⟩
#print axioms chosenJinEnvelopeToPure
end Q484.HeightGrid


