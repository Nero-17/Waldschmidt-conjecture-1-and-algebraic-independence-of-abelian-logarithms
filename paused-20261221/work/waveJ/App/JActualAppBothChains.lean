import JActualAppUniform
import Q484.Spectral.PatternEntropyThree
namespace Q484.Spectral
open Q484.Unnumbered20 Real Q484.Tensor Q484.OneEquation Q484.Perimeter
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

theorem actualBothChains29 (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25)
    {S J T : Type} [Fintype S] [Nontrivial S] [Fintype J] [Fintype T]
    (support : J → Set S) (B : J → Type) [∀ j, Fintype (B j)]
    (hb : ∀ j, 0 < Fintype.card (B j)) (hs : ∀ j, (support j).Nonempty)
    (D : S → Type) [∀ j, Fintype (D j)]
    (read : ∀ j, D j ≃ (∀ k, j ∈ support k → B k))
    (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (inc : S ↪ T) (y : T → ℝ × ℝ) (hy : ∀ j, y (inc j) = p j)
    (Z G : Bool → (∀ j, D j) → ℝ) (b q : Bool → ℕ)
    (hZ : ∀ k z, ∃ a : ℤ, Z k z = (a : ℝ) / 2 ^ b k)
    (hG : ∀ k z, ∃ a : ℤ, G k z = 2 ^ q k * (a : ℝ))
    (M err : Bool → ℝ) (t γ : ℝ) (hq : ∀ k, 0 < q k) (hM : ∀ k, 0 ≤ M k)
    (hγ : γ ∈ Set.Icc (0 : ℝ) (1/2))
    (tree : TreeSpan y Set.univ (1+2*γ))
    (main : ∀ k f, targetImages completeOrdinaryTargetsN6 f →
      f.cost S p D (fun z => (Z k z : ℂ)) ≤ M k) :
    let Y := originalIndicator support B D read
    let ρ := fun k => log (1+3*(frob (Y-Z k-G k) / frob Y)) / log 2 +
      (b k : ℝ) / (b k + (q k : ℝ))
    let w := ∑ j, (log (Fintype.card (B j)) / log 2) * Q484.Tensor.δ (p '' support j)
    let A := siteDiameter p * (log (Fintype.card (∀ j, D j)) / log 2)
    (∀ k, ρ k ≤ 2/3) → (∀ k, ρ k * A ≤ 1) →
    (∀ k, M k ≤ w-t*γ/2+err k) → t*γ-(err false+err true) ≤ 10 := by
  intro Y ρ w A hρ hA hmain
  have hL : 0 ≤ 1+2*γ := by linarith [hγ.1]
  have hupper (k : Bool) : w ≤ M k + ρ k * A + (1+2*γ)*patternEntropy (ρ k) :=
    actualUniform29 extension comparison boundary support B hb hs D read p hp inc y hy
      (Z k) (G k) (b k) (q k) (hZ k) (hG k) (M k) (1+2*γ) (hq k) (hM k) hL
      tree (main k) (hρ k)
  have hlog : log 3 / log 2 ≤ 2 := by
    apply (div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr
    have h := log_le_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) ≤ 2*2)
    rw [Real.log_mul (by norm_num) (by norm_num)] at h
    linarith
  have bound (k : Bool) : t*γ/2-err k ≤ 5 := by
    have hn : 0 ≤ ρ k := by
      unfold ρ
      refine add_nonneg (div_nonneg (log_nonneg ?_) (by positivity)) (by positivity)
      apply le_add_of_nonneg_right
      unfold frob
      positivity
    have he := (patternEntropy_le_log_three (ρ k) ⟨hn,by linarith [hρ k]⟩).trans hlog
    have hent := mul_le_mul_of_nonneg_left he hL
    linarith only [hupper k,hmain k,hA k,hent,hγ.2]
  linarith only [bound false,bound true]

#print axioms actualBothChains29
end Q484.Spectral
