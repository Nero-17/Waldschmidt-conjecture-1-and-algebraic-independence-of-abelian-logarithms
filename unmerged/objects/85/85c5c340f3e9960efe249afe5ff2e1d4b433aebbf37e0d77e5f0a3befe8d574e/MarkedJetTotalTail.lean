import Q484.HeightGrid.SeriesBudget
namespace Q484.HeightGrid
open Q484.Crystal MvPolynomial
set_option maxHeartbeats 1600000

theorem MarkSeries.markedJetTotalTail {I J F K T : Type} [Field F] [NormedField K]
    [CompleteSpace K] [IsUltrametricDist K] (S : MarkSeries I J F T) (c : I → F)
    (σ : F →+* K) (x : MarkParam I J → K) (a : F)
    {gain m P : ℝ} (hg : 0 < gain) (hp : 0 ≤ P) (hm : m ≤ P)
    (R : MarkParam I J → ℝ) (pos : ∀ j, 0 ≤ R j)
    (hx : ∀ j, ‖x (.inl j)‖ ≤ R (.inl j) * (2 : ℝ)^(-gain))
    (hc : ∀ i, ‖σ (c i)‖ ≤ R (.inr i) * (2 : ℝ)^(-gain))
    (hj : ∀ n, ∀ b ∈ S.terms n, ‖eval₂Hom σ x (S.jet n b)‖ *
      ∏ j, R (S.index n b j) ≤ (2 : ℝ)^m)
    (hsum : HasSum (fun n => eval₂Hom σ x (S.layer c n)) (σ a)) :
    ‖σ a - eval₂Hom σ x (jetCut (S.layer c) (seriesCutOrder gain P))‖ ≤
      (2 : ℝ)^(-40 * P) ∧ ‖σ a‖ ≤ (2 : ℝ)^m := by
  have he : eval₂Hom σ x = (eval x).comp (MvPolynomial.map σ) := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp
  rw [he] at hj hsum ⊢
  simp only [RingHom.comp_apply] at hj hsum ⊢
  have h := S.trunc_error c (seriesCutOrder gain P) IsUltrametricDist.norm_add_le_max σ x
    ((2:ℝ)^m) ((2:ℝ)^(-gain)) (by positivity) (by positivity) (gainRatio_lt_one hg)
    R pos hx hc hj
  rw [← hsum.tsum_eq]
  exact ⟨h.1.trans (seriesCutBudget hg hp hm (by positivity) le_rfl),h.2⟩
#print axioms MarkSeries.markedJetTotalTail
end Q484.HeightGrid
