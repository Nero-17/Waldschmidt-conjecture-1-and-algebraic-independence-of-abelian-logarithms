import JLTreeScale


namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Q484.OneEquation Q484.Tensor Q484.Perimeter Real
open scoped Classical
set_option maxHeartbeats 1800000 in
theorem absolute_scale_JMTree {S J : Type} [Fintype S] [Fintype J]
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
    frob (Y-Z-G) ≤ ((2 : ℝ) ^ (U ^ (350 : ℕ)))⁻¹ →
    (∑ j, (log (Fintype.card (A j)) / log 2) * δ (p '' support j)) ≤
      M / (1 + 2 * γ) + ρ * (siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2)) +
        sInf (joiningLengths25 p) * patternEntropy ρ := by
  intro Y ρ herr
  classical
  let a : ∀ j, A j := fun j => Classical.choice (Fintype.card_pos_iff.mp (ha j))
  let z : ∀ i, D i := fun i => (read i).symm (fun j _ => a j)
  have hz : Y z = 1 := by
    dsimp only [Y, originalIndicator]
    try simp only [z, Equiv.apply_symm_apply]
    first
    | solve | simp
    | apply if_pos
      exact ⟨a, by intros; rfl⟩
    | apply if_pos
      intros
      rfl
  have hY : 1 ≤ frob Y := by
    unfold frob
    apply Real.one_le_sqrt.mpr
    have h := Finset.single_le_sum (f := fun i => (Y i) ^ 2)
      (fun i _ => sq_nonneg (Y i)) (Finset.mem_univ z)
    simpa only [hz, one_pow] using h
  refine actual_scale_JLTree p hp_inj support A ha hs D read Z G b q hZ hG hq
    extension comparison boundary flat hne γ M hγ hbq hM U hU bound ?_
  have hpos : 0 < frob Y := lt_of_lt_of_le zero_lt_one hY
  have hnonneg : 0 ≤ frob (Y-Z-G) := by
    unfold frob
    exact Real.sqrt_nonneg _
  change |frob (Y-Z-G) / frob Y| ≤ _
  rw [abs_of_nonneg (div_nonneg hnonneg hpos.le)]
  exact (div_le_self hnonneg hY).trans herr

#print axioms absolute_scale_JMTree
end Q484.Crystal.NeroFirstCopy
