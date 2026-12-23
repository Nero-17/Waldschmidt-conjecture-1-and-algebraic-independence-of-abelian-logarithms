import Q484Recovery113
namespace Q484.Spectral
open Q484.Tensor Real
open scoped Classical
set_option maxHeartbeats 1100000

theorem n50_original_data {S J : Type} [Fintype S] [Fintype J]
    (support : J → Set S) (B : J → Type) [∀ j, Fintype (B j)]
    (hb : ∀ j, 0 < Fintype.card (B j))
    (D : S → Type) [∀ i, Fintype (D i)]
    (read : ∀ i, D i ≃ (∀ j, i ∈ support j → B j))
    (Z G E : (∀ i, D i) → ℝ) (split : originalIndicator support B D read = Z + G + E)
    (b q : ℕ) (hq : 0 < q) :
    let Y := originalIndicator support B D read
    let ε := frob E / frob Y
    let ρ := log (1 + 3 * ε) / log 2 + (b : ℝ) / (b + (q : ℝ))
    Y ≠ 0 ∧ 1 ≤ frob Y ∧
    Fintype.card (∀ i, D i) = ∏ i, Fintype.card (D i) ∧
    0 < Fintype.card (∀ i, D i) ∧
    ε = frob (Y - Z - G) / frob Y ∧ 0 ≤ ε ∧ 0 ≤ ρ := by
  intro Y ε ρ
  let a : ∀ j, B j := fun j => Classical.choice (Fintype.card_pos_iff.mp (hb j))
  let x : ∀ i, D i := fun i => (read i).symm (fun j _ => a j)
  have hx : Y x = 1 := by
    unfold Y originalIndicator
    apply if_pos
    exact ⟨a, fun i j h => by simp [x]⟩
  have hy : 1 ≤ frob Y := by
    unfold frob
    rw [Real.le_sqrt (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    have hs := Finset.single_le_sum (f := fun z => (Y z)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
    rw [hx] at hs
    exact hs
  have he : 0 ≤ ε := div_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hy)
  refine ⟨?_,hy,Fintype.card_pi,Fintype.card_pos_iff.mpr ⟨x⟩,?_,he,?_⟩
  · intro h
    rw [h, Pi.zero_apply] at hx
    exact zero_ne_one hx
  · have herr : Y - Z - G = E := by
      change originalIndicator support B D read - Z - G = E
      rw [split]
      abel
    rw [herr]
  · exact add_nonneg (div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by norm_num)))
      (div_nonneg (Nat.cast_nonneg _) (by positivity))
end Q484.Spectral
