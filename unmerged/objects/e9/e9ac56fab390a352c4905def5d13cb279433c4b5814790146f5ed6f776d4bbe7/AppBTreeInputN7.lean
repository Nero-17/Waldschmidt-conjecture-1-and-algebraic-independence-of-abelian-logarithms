import Q484.Perimeter.UniformSteiner
import Q484.Perimeter.Uniform
import Q484.Spectral.PatternEntropyThree

namespace Q484.Unnumbered
open Q484.Perimeter Q484.Spectral Q484.Tensor Real
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

theorem appBTreeInputN7 {V : Type} (x : V → ℝ × ℝ) (v : ℕ → V)
    (parent : ℕ → ℕ) (n : ℕ)
    (prior : ∀ k < n, parent k ≤ k)
    (fresh : ∀ k < n, ∀ i ≤ k, v i ≠ v (k+1))
    (cover : ∀ a, ∃ i ≤ n, v i = a) :
    TreeSpan x Set.univ
      (∑ k ∈ Finset.range n, cartesianLength (x (v (parent k))) (x (v (k+1)))) := by
  have chain (j : ℕ) (hj : j ≤ n) :
      TreeSpan x {a | ∃ i ≤ j, v i = a}
        (∑ k ∈ Finset.range j, cartesianLength (x (v (parent k))) (x (v (k+1)))) := by
    induction j with
    | zero =>
      have eq : {a | ∃ i ≤ 0, v i = a} = ({v 0} : Set V) := by
        ext a
        simp [eq_comm]
      rw [eq, Finset.range_zero, Finset.sum_empty]
      exact TreeSpan.root _
    | succ j ih =>
      have eq : {a | ∃ i ≤ j+1, v i = a} =
          insert (v (j+1)) {a | ∃ i ≤ j, v i = a} := by
        ext a
        constructor
        · rintro ⟨i,hi,rfl⟩
          by_cases h : i = j+1
          · exact Or.inl (congrArg v h)
          · exact Or.inr ⟨i,by omega,rfl⟩
        · rintro (rfl | ⟨i,hi,rfl⟩)
          · exact ⟨j+1,le_rfl,rfl⟩
          · exact ⟨i,by omega,rfl⟩
      rw [eq, Finset.sum_range_succ]
      refine TreeSpan.step (ih (by omega)) ⟨parent j,prior j hj,rfl⟩ ?_
      rintro ⟨i,hi,he⟩
      exact fresh j hj i hi he
  have eq : {a | ∃ i ≤ n, v i = a} = Set.univ := Set.eq_univ_of_forall cover
  exact eq ▸ chain n le_rfl

/-- Appendix B, application to the chains. K simultaneously bounds the tree
length, the scaled entry cost and the coefficient of the linear overhead. -/
theorem uniform_chain_tree_inputN7 {S J : Type} [Fintype S] [Fintype J]
    (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j)) (hs : ∀ j, (support j).Nontrivial)
    (D : S → Type) [∀ i, Fintype (D i)] (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    (Z G : (∀ i, D i) → ℝ) (b q : ℕ)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ)) (hq : 0 < q)
    (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (terminal : fixedTerminalFlux targets)
    (M : ℝ) {V : Type} [Fintype V] (e : S ↪ V) (x : V → ℝ × ℝ)
    (coord : ∀ i, x (e i) = p i)
    (v : ℕ → V) (parent : ℕ → ℕ) (n : ℕ)
    (prior : ∀ k < n, parent k ≤ k)
    (fresh : ∀ k < n, ∀ i ≤ k, v i ≠ v (k+1))
    (cover : ∀ a, ∃ i ≤ n, v i = a)
    (hM : 0 ≤ M)
    (bound : ∀ T ∈ targets, ∀ a : ℝ, 0 < a → ∀ y : S → T.Y,
      (∀ i j, a * T.dist (y i) (y j) ≤ cartesianLength (p i) (p j)) →
      a * T.cost S y D (fun i => (Z i : ℂ)) ≤ M) :
    let L := ∑ k ∈ Finset.range n, cartesianLength (x (v (parent k))) (x (v (k+1)))
    let Y := originalIndicator support A D read
    let ρ := log (1+3*(frob (Y-Z-G) / frob Y)) / log 2 + (b : ℝ) / (b + (q : ℝ))
        let w := ∑ j, (log (Fintype.card (A j)) / log 2) * δ (p '' support j)
    ∀ U K gap : ℝ, 2 ≤ U → L ≤ K →
      siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2) ≤ K * U^101 →
      ρ * U^101 ≤ 1 → M ≤ w - gap + K * U → K * U + 3*K < gap → False := by
  intro L Y ρ w U K gap hu hl hd he hm hg
  have tree : TreeSpan x Set.univ L := appBTreeInputN7 x v parent n prior fresh cover
  have hk : 0 ≤ K := tree.nonneg.trans hl
  have hr : 0 ≤ ρ := by
    have hf : 0 ≤ frob (Y-Z-G) / frob Y := div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
    exact add_nonneg (div_nonneg (log_nonneg (le_add_of_nonneg_right (by positivity)))
      (log_nonneg (by norm_num))) (by positivity)
  have hpow : 2 ≤ U^101 := hu.trans (le_self_pow₀ (by linarith : 1 ≤ U) (by decide))
  have ht : ρ ≤ 2/3 := by linarith only [mul_le_mul_of_nonneg_left hpow hr, he]
  have hgrid := uniform_network_steiner p hp support A ha hs D read Z G b q hZ hG hq
    targets ord ext terminal M L e x coord tree hM bound ht
  change w ≤ M + ρ * _ + L * patternEntropy ρ at hgrid
  have hd' := (mul_le_mul_of_nonneg_left hd hr).trans
    (show ρ * (K * U^101) ≤ K by nlinarith only [mul_le_mul_of_nonneg_left he hk])
  have hlog : log 3 / log 2 ≤ 2 := by
    rw [div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
    have h := log_le_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) ≤ 2^2)
    rw [log_pow] at h
    norm_num at h
    exact h
  have hh := mul_le_mul_of_nonneg_left
    ((patternEntropy_le_log_three ρ ⟨hr, by linarith⟩).trans hlog) tree.nonneg
  linarith only [hgrid, hd', hh, hl, hm, hg]

end Q484.Unnumbered

#print axioms Q484.Unnumbered.uniform_chain_tree_inputN7

