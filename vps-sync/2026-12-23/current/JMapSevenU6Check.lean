import Q484.Unnumbered.DimTwoActual23

namespace Q484.Unnumbered.DimTwo

/-- Every coordinate bound on every integral basis has square strictly above
the join index at the very level witnessing the product budget. -/
theorem U6Check (j b k : ℕ) (hj : 7 ≤ j) (hb : 4 ≤ b) (hk : 2 ≤ k) :
    let D : ℕ := 2^j
    let M : ℕ := 3^(j^2)
    let N := (D*M)^k
    let H := ⌊((2:ℝ)^j) ^ ((2:ℝ)/3)⌋₊
    ∃ (hd : D ∣ N) (hm : M ∣ N),
      (congruences hb hd hm).ker.index = D * M ∧
      ((congruences hb hd hm).ker ⊔ (columns b N H).range).index = D ∧
      (D:ℝ) ^ ((1:ℝ)/4 + 2 * (1 / (100 * (b:ℝ) * k)) * k * 2) * H ≤ (D:ℝ) ∧
      ∀ {ι : Type} [Fintype ι] (v : Module.Basis ι ℤ (ℤ × ℤ)) (B : ι → ℝ),
        (∀ i l, ((integralColumns b H (v i) l).natAbs : ℝ) ≤ B i) →
        ∃ i, (((congruences hb hd hm).ker ⊔ (columns b N H).range).index : ℝ) < (B i)^2 := by
  intro D M N H
  obtain ⟨_, _, _, _, _, _, _, _, hd, hm, idx, join, budget, strict⟩ :=
    dimTwoActual23 j b k hj hb hk
  refine ⟨hd, hm, idx, join, budget, ?_⟩
  intro ι _ v B hB
  obtain ⟨i, hi⟩ := strict v
  refine ⟨i, ?_⟩
  rw [join]
  exact hi.trans_le (pow_le_pow_left₀ (by positivity) (hB i ⟨1, by omega⟩) 2)

#print axioms dimTwoActual23
#print axioms U6Check
end Q484.Unnumbered.DimTwo
