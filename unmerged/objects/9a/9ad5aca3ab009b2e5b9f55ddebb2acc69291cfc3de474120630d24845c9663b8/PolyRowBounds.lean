import Q484.QuantFull.RowConvolution
import Q484.MixedFull.MixedTrimArch
import Q484.MixedFull.MarkedWeightHeight
namespace Q484.QuantTheta
open Q484.Mixed Q484.Local Q484.Main Q484.Smooth NumberField MvPolynomial
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem polyRowBounds {I T G Ω F : Type} [Fintype I] [Fintype T] [DecidableEq I]
    [DecidableEq T] [Field F] [NumberField F] {d cut J N : ℕ} [NeZero N]
    (ιe : Fin d ≃ Letter (I ⊕ T)) (row : G → ℕ) (ζ : G → T → Fˣ)
    (χ : Ω → T → ℤ) (t : Fin d) {B : ℝ}
    (hr : ∀ y, row y ≤ N) (hζ : ∀ y i, (ζ y i : F)^N = 1)
    (hχ : ∀ u, (∑ i, |(χ u i : ℝ)|) ≤ B)
    (P : Ω → G → (Fin d → ℕ) → MvPolynomial (I ⊕ T) F)
    {D₁ : ℕ} {H A : ℝ} (bad : InfinitePlace F → Finset G)
    (hp : ∀ u y j, (∑ i, j i) ≤ J → (P u y j).totalDegree ≤ D₁)
    (hj : ∀ y, jointEnvelope (K := F) (fun z => ∃ u j, (∑ i, j i) ≤ J ∧ ∃ m,
      (P u y j).coeff m = z) H)
    (ha : ∀ l u y, y ∉ bad l → ∀ j, (∑ i, j i) ≤ J → ∀ m,
      ‖l.embedding ((P u y j).coeff m)‖ ≤ A) :
    let W := fun u (_ : G) =>
      markedWeight I (χ u) t (fun i => (gridWeight ιe (χ u) i : F))
    let Q := fun u y => correctedTorusJet I (row y) N (ζ y) (χ u) t (W u y) cut
    let bound := (Fintype.card (JetIndex d (J+1)) : ℝ) *
      (((cut : ℝ)+1)^Fintype.card (I ⊕ T) *
        ((((cut : ℝ)+1)^Fintype.card (I ⊕ T) * (((cut : ℝ)+1) * (max 1 B)^cut)) *
          (2 ^ Fintype.card (I ⊕ T) * max 1 B)^J))
    let H₂ := ((Real.log ((N ^ cut * cut.factorial : ℕ) : ℝ) + cut * Real.log (max 1 B)) +
        (Real.log (J.factorial : ℝ) + J * Real.log (max 1 B)) +
        Real.log (((Fintype.card (Fin (cut+1)) : ℝ) + 1) *
          ((cut : ℝ) + 1) ^ Fintype.card (I ⊕ T)) +
        (J * (Real.log (max 1 B) + Real.log (2 * ((1 : ℝ) + 1) ^ Fintype.card (I ⊕ T))) +
          Real.log (J.factorial : ℝ)) +
        Real.log (((Fintype.card (JetIndex d (J+1)) : ℝ) + 1) *
          ((cut : ℝ) + 1) ^ Fintype.card (I ⊕ T)))
    (∀ y, jointEnvelope (K := F) (fun z => ∃ u k, (∑ j, k j) ≤ J ∧ ∃ m,
      (jetConvolution (P u y) (Q u y) k).coeff m = z)
      (H + H₂ + Real.log (((Fintype.card (JetIndex d (J+1)) : ℝ) + 1) *
        ((D₁ : ℝ) + 1) ^ Fintype.card (I ⊕ T)))) ∧
    (∀ l u y, y ∉ bad l → ∀ k, (∑ j, k j) ≤ J → ∀ m,
      ‖l.embedding ((jetConvolution (P u y) (Q u y) k).coeff m)‖ ≤
        (Fintype.card (JetIndex d (J+1)) : ℝ) *
          (((D₁ : ℝ)+1)^Fintype.card (I ⊕ T) * (A*bound))) := by
  intro W Q bound H₂
  constructor
  · have hw : ∀ u y i, (W u y i).totalDegree ≤ 1 := fun u y i => markedWeight_degree _ _ _ _
    have hQ := correctedTorusJetEnvelope J cut N 1 B (Real.log (max 1 B)) row ζ χ t W
      (NeZero.pos N) hr hζ hχ hw (markedWeightHeight F I B χ t (fun u (_ : G) =>
        gridWeight ιe (χ u)) hχ (fun u _ i => (gridWeightAbs ιe (χ u) i).trans (hχ u)))
    intro y
    refine rowConvolutionJoint (D₂ := cut + J*1) (fun u => P u y) (fun u => Q u y)
      (fun u => hp u y) (fun u k hk => correctedTorusJet_degree _ _ _ _ _ _ _ _ hk (hw u y))
      (hj y) (hQ.mono ?_ le_rfl)
    rintro z ⟨u,k,hk,m,h⟩
    exact ⟨u,y,k,hk,m,h⟩
  · intro l u y hy
    exact jetConvolutionArch l.embedding _ _ (hp u y) (ha l u y hy)
      (correctedGridArch l.embedding ιe (row y) N (ζ y) (χ u) t cut J B
        (NeZero.pos N) (hr y) (hζ y) (hχ u))

#print axioms polyRowBounds
end Q484.QuantTheta
