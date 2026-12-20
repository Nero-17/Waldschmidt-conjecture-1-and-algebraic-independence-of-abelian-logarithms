import JKTreeNormalized


namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Q484.OneEquation Q484.Tensor Q484.Perimeter Real
open scoped Classical
set_option maxHeartbeats 1800000 in
theorem actual_scale_JLTree {S J : Type} [Fintype S] [Fintype J]
    (p : S → ℝ × ℝ) (hp_inj : Function.Injective p)
    (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j)) (hs : ∀ j, (support j).Nontrivial)
    (D : S → Type) [∀ i, Fintype (D i)] (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    (Z G : (∀ i, D i) → ℝ) (b q : ℕ)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ)) (hq : 0 < q)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (flat : atgComplexFlat25)
    (hne : (joiningLengths25 p).Nonempty)
    
    (γ M : ℝ) (hγ : 0 ≤ γ) (hbq : b ≤ q) (hM : 0 ≤ M)
    (U : ℕ) (hU : 2 ≤ U)
    (bound : ∀ T ∈ ordinaryTargets, ∀ y : S → T.Y,
      (∀ i j, T.dist (y i) (y j) ≤ (1 + 2 * γ) * cartesianLength (p i) (p j)) →
      T.cost S y D (fun i => (Z i : ℂ)) ≤ M) :
    let Y := originalIndicator support A D read
    let ρ := log (1+3*(frob (Y-Z-G) / frob Y)) / log 2 + (b : ℝ) / (b + (q : ℝ))
    |frob (Y-Z-G) / frob Y| ≤ ((2 : ℝ) ^ (U ^ (350 : ℕ)))⁻¹ →
    (∑ j, (log (Fintype.card (A j)) / log 2) * δ (p '' support j)) ≤
      M / (1 + 2 * γ) + ρ * (siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2)) +
        sInf (joiningLengths25 p) * patternEntropy ρ := by
  intro Y ρ herr
  have hp : 0 < 1 + 2 * γ := by positivity
  refine normalized_inf_JKTree p hp_inj support A ha hs D read Z G b q hZ hG hq
    extension comparison boundary flat hne (1 + 2 * γ) M hp hM bound ?_
  have hlog : (1 : ℝ) / 2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [log_inv] at h
    linarith
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hb' : (b : ℝ) ≤ q := by exact_mod_cast hbq
  have hexp : 6 ≤ U ^ (350 : ℕ) := by
    calc
      6 ≤ (2 : ℕ) ^ (3 : ℕ) := by decide
      _ ≤ U ^ (3 : ℕ) := Nat.pow_le_pow_left hU _
      _ ≤ U ^ (350 : ℕ) := Nat.pow_le_pow_right (by omega) (by decide)
  have hsmall : |frob (Y-Z-G) / frob Y| ≤ 1/36 := by
    refine herr.trans ?_
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (le_trans (by norm_num : (36 : ℝ) ≤ 2 ^ (6 : ℕ))
        (pow_le_pow_right₀ (by norm_num) hexp))
  obtain ⟨hlo, hhi⟩ := abs_le.mp hsmall
  have hα : log (1+3*(frob (Y-Z-G) / frob Y)) / log 2 ≤ 1/6 := by
    apply (div_le_iff₀ (by linarith : 0 < log 2)).mpr
    exact (log_le_sub_one_of_pos (by linarith : 0 < 1+3*(frob (Y-Z-G) / frob Y))).trans
      (by linarith)
  have hβ : (b : ℝ) / (b + (q : ℝ)) ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity : 0 < (b : ℝ) + q)).mpr
    linarith
  exact (add_le_add hα hβ).trans (by norm_num)

#print axioms actual_scale_JLTree
end Q484.Crystal.NeroFirstCopy
