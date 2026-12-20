import Q484.HeightFull.ChosenPsiJet
import Q484.HeightFull.MarkedJetTotalTail
namespace Q484.HeightGrid
open Q484.Mixed Q484.Readout Q484.PositiveSection Q484.Crystal MvPolynomial Filter Topology
open scoped Classical
set_option maxHeartbeats 1600000
variable {F K A T I J : Type} [Field F] [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [Fintype A] {d : ℕ} [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem markedPsiLimit (e : Fin d ≃ Col I J) (row col : J → I)
    (W : Col I J → A → MvPolynomial A F) (y : A → F)
    (terms : ℕ → Finset T) (q : ℕ → T → MvPolynomial A F)
    (index : ∀ h, T → Fin h → MarkParam I J) (k : Fin d → ℕ)
    (c : I → F) (σ : F →+* K) (x : MarkParam I J → K) (a : F)
    {gain m : ℝ} (hg : 0 < gain)
    (R : MarkParam I J → ℝ) (pos : ∀ j, 0 ≤ R j)
    (hx : ∀ j, ‖x (.inl j)‖ ≤ R (.inl j) * (2 : ℝ)^(-gain))
    (hc : ∀ i, ‖σ (c i)‖ ≤ R (.inr i) * (2 : ℝ)^(-gain))
    (hj : ∀ n, ∀ b ∈ terms n, ‖eval₂Hom σ x (chosenMarkedJet e row col W (q n b) y k)‖ *
      ∏ j, R (index n b j) ≤ (2 : ℝ)^m)
    (hlim : Tendsto (fun n => eval₂Hom σ x (chosenSymbolicJet (chosenMarkedField e row col W)
      (chosenPsiCut terms q index c n) (C ∘ y) k)) atTop (𝓝 (σ a))) :
    HasSum (fun n => eval₂Hom σ x ((chosenPsiSeries e row col W y terms q index k).layer c n)) (σ a) := by
  let S := chosenPsiSeries e row col W y terms q index k
  let f := fun n => eval₂Hom σ x (S.layer c n)
  have bound (n : ℕ) : ‖f n‖ ≤ (2:ℝ)^m * ((2:ℝ)^(-gain))^n := by
    unfold f
    change ‖eval₂ σ x _‖ ≤ _
    rw [eval₂_eq_eval_map]
    apply markedCoordinate_gauss IsUltrametricDist.norm_add_le_max n (terms n)
      (fun b => chosenMarkedJet e row col W (q n b) y k) c (index n) σ x _ _
      (by positivity) (by positivity) R pos hx hc
    intro b hb
    rw [← eval₂_eq_eval_map]
    exact hj n b hb
  have hs : Summable f := ((summable_geometric_of_lt_one (by positivity)
    (gainRatio_lt_one hg)).mul_left ((2:ℝ)^m)).of_norm_bounded bound
  have ht := hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hl : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n+1), f i) atTop (𝓝 (σ a)) := by
    apply hlim.congr'
    filter_upwards with n
    have h := chosenPsiJet_eval e row col W y terms q index c n k σ x
    simp only [jetCut,map_sum] at h
    exact h.symm
  have eq : ∑' n, f n = σ a := tendsto_nhds_unique ht hl
  exact eq ▸ hs.hasSum
#print axioms markedPsiLimit
end Q484.HeightGrid
