import Q484.SignedFull.SingleLetterSum83

namespace Q484.HeightGrid
open Q484.Readout Q484.Local Q484.Height Q484.Crystal MvPolynomial
open scoped Classical
set_option maxHeartbeats 3000000

theorem singleLetterRecv83 {D d : ℕ} {I J A T F V U K : Type} [Field F] [CharZero F]
    [NormedField K] [IsUltrametricDist K] [Fintype A] [Fintype U]
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (idx : Fin D ≃ Col I J) (e : Fin d ≃ SingleCol I J)
    (row col : J → I) (W : Col I J → A → MvPolynomial A F)
    (point : A → F) (terms : ℕ → Finset T) (q : ℕ → T → MvPolynomial A F)
    (index : ∀ h, T → Fin h → MarkParam I J) (c : I → F) (cut : ℕ)
    (raw : Fin D → U → MvPolynomial U F) (pt : U → F)
    (axis : V → MvPolynomial U F) (p : MvPolynomial V F) (σ : F →+* K)
    (x : MarkParam I J → K) (prec recv : ℝ) (order : ℕ) :
    let π := e.symm ∘ collapseCol ∘ idx
    let gen := fun j => algebraicJet (fun i => hjetField raw i) (eval pt) (axis j)
    let poly := fun l => jetCut ((chosenPsiSeries idx row col W point terms q index l).layer c) cut
    (∀ l, (∑ i, l i) ≤ order →
      ‖σ (letterCoeff p gen l) - eval x (MvPolynomial.map σ (poly l))‖ ≤ (2:ℝ)^(-40*prec) ∧
      ‖σ (letterCoeff p gen l)‖ ≤ (2:ℝ)^recv) →
    let single := fun j => algebraicJet (fun i => hjetField (rank61SingleFields π raw) i)
      (eval pt) (axis j)
    ∀ k, (∑ i, k i) ≤ order →
      ‖σ (letterCoeff p single k) - eval x (MvPolynomial.map σ
        (rank61SingleSymbolic idx e row col W point (chosenPsiCut terms q index c cut) k))‖ ≤
        (2:ℝ)^(-40*prec) ∧ ‖σ (letterCoeff p single k)‖ ≤ (2:ℝ)^recv := by
  intro π gen poly h single k hk
  have valid (l : Fin D → ℕ) (hl : l ∈ (rank61Labels D (∑ i, k i)).filter
      (fun l => rank61Push π l = k)) : (∑ i, l i) ≤ order := by
    obtain ⟨w,_,hw⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hl).1
    rw [← hw,wordIndex_sum]
    exact hk
  unfold single
  rw [singleLetterSum83,rank61SinglePsiSum,map_sum,map_sum,map_sum,← Finset.sum_sub_distrib]
  constructor
  · apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    exact fun l hl => (h l (valid l hl)).1
  · apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    exact fun l hl => (h l (valid l hl)).2

#print axioms singleLetterRecv83
end Q484.HeightGrid
