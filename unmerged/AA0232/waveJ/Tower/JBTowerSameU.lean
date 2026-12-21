import JATowerOutput
namespace Q484.Local
open NumberField IsDedekindDomain MvPolynomial
open scoped NumberField

set_option maxHeartbeats 1800000 in
theorem groupedTowerReceiving60 {F W I D V S : Type} [Field F] [NumberField F]
    (ρ : ℝ) (hρ : 8 ≤ ρ) (N : ℕ) [DecidableEq D] [Fintype D] [Fintype I] [DecidableEq I]
    (fw : fullBallApproximation F)
    (K : W → Type) [∀ w, NormedField (K w)] [∀ w, Algebra F (K w)]
    (prime : W → HeightOneSpectrum (𝓞 F))
    (compat : ∀ w (x : F), ‖algebraMap F (K w) x‖ ≤ 1 → (prime w).valuation F x ≤ 1)
    (ultra : ∀ w (x y : K w), ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (T B c : ℕ) (ht : ∀ g, Q484.HeightGrid.towerBlockLength N ⌈ρ^60⌉₊ g ≤ T)
    (r : (Fin (N / ⌈ρ^60⌉₊)) → Finset (FinitePlace F))
    (bad : ∀ g, FinitePlace F → Finset (Fin (Q484.HeightGrid.towerBlockLength N ⌈ρ^60⌉₊ g)))
    (bad' : ∀ g, InfinitePlace F → Finset (Fin (Q484.HeightGrid.towerBlockLength N ⌈ρ^60⌉₊ g)))
    (Mf : (Fin (N / ⌈ρ^60⌉₊)) → FinitePlace F → ℝ) (Ma : (Fin (N / ⌈ρ^60⌉₊)) → InfinitePlace F → ℝ)
    (f : ∀ g, Fin (Q484.HeightGrid.towerBlockLength N ⌈ρ^60⌉₊ g) → FinitePlace F → ℝ) (a : ∀ g, Fin (Q484.HeightGrid.towerBlockLength N ⌈ρ^60⌉₊ g) → InfinitePlace F → ℝ)
    (H R : ℝ) (hh : 0 ≤ H)
    (hc : ∀ g l, (bad g l).card ≤ c)
    (hs : ∀ g l, l ∉ r g → bad g l = ∅)
    (htwo : ∀ g (l : FinitePlace F), l ∉ r g → l ((2 : F)^B) = 1)
    (hone : ∀ g l, l ∉ r g → Mf g l = 1)
    (hval : ∀ g (l : FinitePlace F), l ∈ r g → ∃ x : F, x ≠ 0 ∧ l x = Mf g l)
    (hm : ∀ g l, 1 ≤ Mf g l) (hm' : ∀ g l, 0 < Ma g l)
    (hf : ∀ g l, l ∈ r g → Real.log (Mf g l) ≤ ∑ i, f g i l)
    (ha : ∀ g l, Real.log (Ma g l) ≤ ∑ i, a g i l)
    (hrow : ∀ g i, coefficientCost (r g) (f g i) (a g i) ≤ H)
    (hb : ballThreshold F + T * H ≤ B * Real.log 2)
    (hd : ∀ w, ‖algebraMap F (K w) ((T.factorial : F)^c * (2 : F)^B)‖⁻¹ ≤ R)
    (hr : 0 ≤ R) (idx : I ≃ Σ g, Fin (Q484.HeightGrid.towerBlockLength N ⌈ρ^60⌉₊ g) × D)
    (raw : S → ∀ g, Matrix (Fin (Q484.HeightGrid.towerBlockLength N ⌈ρ^60⌉₊ g) × D) (Fin (Q484.HeightGrid.towerBlockLength N ⌈ρ^60⌉₊ g) × D) (MvPolynomial V F))
    (b : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (X Y : ℝ) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hcinf : ∀ g l, (bad' g l).card ≤ c)
    (hu : ∀ g i h, ‖rowVandermonde (rowNode (s := Q484.HeightGrid.towerBlockLength N ⌈ρ^60⌉₊ g) ℂ) c i h‖ ≤ X)
    (hl : ∀ g l h j, ‖rowLagrange (rowNode ℂ) (bad' g l) c h j‖ ≤ Y)
    (block : ∀ g u (i j : Fin (Q484.HeightGrid.towerBlockLength N ⌈ρ^60⌉₊ g) × D), i.1 ≠ j.1 → raw u g i j = 0)
    (full : ∀ g (l : FinitePlace F) u d i k r, l ((raw u g (i,k) (i,r)).coeff d) ≤ Mf g l)
    (reg : ∀ g (l : FinitePlace F) u d i, i ∉ bad g l → ∀ k r,
      l ((raw u g (i,k) (i,r)).coeff d) ≤ (2 : ℝ) ^ b l)
    (full' : ∀ g (l : InfinitePlace F) u d i k r,
      ‖l.embedding ((raw u g (i,k) (i,r)).coeff d)‖ ≤ Ma g l)
    (reg' : ∀ g (l : InfinitePlace F) u d i, i ∉ bad' g l → ∀ k r,
      ‖l.embedding ((raw u g (i,k) (i,r)).coeff d)‖ ≤ (2 : ℝ) ^ aa l) :
    ∃ U : Matrix I I F, ((1 - U).rank : ℝ) * ρ^60 ≤ (Fintype.card I : ℝ) * (c : ℝ) ∧ (1 - U).rank ≤ (∑ _g : (Fin (N / ⌈ρ^60⌉₊)), c * Fintype.card D) ∧
      (∀ (order : W → Equiv.Perm I) (w : W),
        let C := Matrix.reindex (order w) (order w) U
        (1 - C).rank = (1 - U).rank ∧
        (∀ i j, ‖algebraMap F (K w) (C i j)‖ ≤ max 1 R) ∧
        (∀ P A B' : Matrix I I F,
          P * (A * C - B') = P * A * (C - 1) + P * (A - B') ∧
          ((P * A * (C - 1)).rank : ℝ) * ρ^60 ≤ (Fintype.card I : ℝ) * (c : ℝ))) ∧
      (∀ P A B' : Matrix I I F,
        P * (A * U - B') = P * A * (U - 1) + P * (A - B') ∧
        ((P * A * (U - 1)).rank : ℝ) * ρ^60 ≤ (Fintype.card I : ℝ) * (c : ℝ)) ∧
      (∀ w i j, ‖algebraMap F (K w) (U i j)‖ ≤ max 1 R) ∧
      (∀ (l : FinitePlace F) (u : S) i j (d : V →₀ ℕ),
        l (((sumGrid idx (raw u)).map (fun q => q.coeff d) * U) i j) ≤
          max (l ((2 : F) ^ B))⁻¹ ((2 : ℝ) ^ b l * (l ((T.factorial : F) ^ c))⁻¹)) ∧
      (∀ (l : InfinitePlace F) (u : S) i j (d : V →₀ ℕ),
        ‖l.embedding (((sumGrid idx (raw u)).map (fun q => q.coeff d) * U) i j)‖ ≤
          (2 : ℝ) ^ aa l + c * (X * ((2 : ℝ) ^ aa l * Y + 1))) := by
  obtain ⟨U, scaled, rankBound, change, norms, bounds⟩ := groupedTowerOutput60 ρ hρ N fw K prime compat ultra
    T B c ht r bad bad' Mf Ma f a H R hh hc hs htwo hone hval hm hm' hf ha hrow hb hd
    hr idx raw b aa X Y hx hy hcinf hu hl block full reg full' reg'
  refine ⟨U, scaled, rankBound, ?_, change, norms, bounds⟩
  intro order w
  let C := Matrix.reindex (order w) (order w) U
  have he : 1 - C = Matrix.reindex (order w) (order w) (1 - U) := by
    ext i j
    simp [C, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
  have same : (1 - C).rank = (1 - U).rank := by
    rw [he, Matrix.rank_reindex]
  refine ⟨same, ?_, ?_⟩
  · intro i j
    exact norms w ((order w).symm i) ((order w).symm j)
  · intro P A B'
    exact Q484.HeightGrid.towerGroupedChangeRank60 ρ hρ N c idx P A B' C
      (same.le.trans rankBound)
end Q484.Local
