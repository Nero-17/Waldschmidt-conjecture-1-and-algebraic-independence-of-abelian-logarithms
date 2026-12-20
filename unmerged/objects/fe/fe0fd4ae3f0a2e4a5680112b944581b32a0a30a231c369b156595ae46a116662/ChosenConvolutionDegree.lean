import Q484.MixedFull.CorrectedTorusEnvelope
import Q484.MixedFull.MarkedWeight
namespace Q484.HeightGrid
open Q484.Mixed MvPolynomial
open scoped Classical

theorem chosenConvolutionDegree {F I T S Y : Type} [Field F] [Fintype I] [Fintype T]
    {l J cut N : ℕ} (P : S → Y → (Fin l → ℕ) → MvPolynomial (I ⊕ T) F)
    (row : Y → ℕ) (root : Y → T → Fˣ) (χ : S → T → ℤ) (t₀ : Fin l)
    (W₁ : S → Fin l → MvPolynomial (I ⊕ T) F)
    (hp : ∀ u y j, (∑ i, j i) ≤ J → (P u y j).totalDegree ≤ 2*(cut+J)+cut)
    (hw : ∀ u i, (W₁ u i).totalDegree ≤ 1) :
    let Z := fun u y j => correctedTorusJet I (row y) N (root y) (χ u) t₀ (W₁ u) cut j
    ∀ u y j, (∑ i, j i) ≤ J →
      (Q484.Mixed.jetConvolution (P u y) (Z u y) j).totalDegree ≤ 2*(cut+J)+cut+(cut+J*1) := by
  intro Z u y j hj
  have le (k : Fin l → ℕ) (hk : k ≤ j) : (∑ i, k i) ≤ J :=
    (Finset.sum_le_sum (fun i _ => hk i)).trans hj
  exact jetConvolution_degree _ _ (fun k hk => hp u y k (le k hk))
    (fun k hk => correctedTorusJet_degree _ _ _ _ _ _ _ _ (le k hk) (hw u))

theorem chosenMarkedConvolutionDegree {F I T S Y : Type} [Field F] [Fintype I] [Fintype T]
    {l J cut N : ℕ} (P : S → Y → (Fin l → ℕ) → MvPolynomial (I ⊕ T) F)
    (row : Y → ℕ) (root : Y → T → Fˣ) (χ : S → T → ℤ) (t₀ : Fin l)
    (weight : S → Fin l → F)
    (hp : ∀ u y j, (∑ i, j i) ≤ J → (P u y j).totalDegree ≤ 2*(cut+J)+cut) :
    let W₁ := fun u => markedWeight I (χ u) t₀ (weight u)
    let Z := fun u y j => correctedTorusJet I (row y) N (root y) (χ u) t₀ (W₁ u) cut j
    ∀ u y j, (∑ i, j i) ≤ J →
      (Q484.Mixed.jetConvolution (P u y) (Z u y) j).totalDegree ≤ 2*(cut+J)+cut+(cut+J*1) :=
  chosenConvolutionDegree (N := N) P row root χ t₀ _ hp (fun u => markedWeight_degree (χ u) t₀ (weight u))
#print axioms chosenMarkedConvolutionDegree
end Q484.HeightGrid
