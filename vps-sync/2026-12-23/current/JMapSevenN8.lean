import JMapSevenN8Check
namespace Q484.Local
open NumberField
open scoped NumberField

variable {F G D S : Type} [Field F] [NumberField F] [Fintype G] [Fintype D]
  {t : G → ℕ}
set_option maxHeartbeats 2400000 in
theorem n8CommonRightFactor {I : Type} [DecidableEq G] [Fintype I] [DecidableEq I]
    [DecidableEq D] (fw : fullBallApproximation F)
    (T c : ℕ) (hT : 1 ≤ T) (ht : ∀ g, t g ≤ T)
    (idx : I ≃ Σ g, Fin (t g) × D)
    (raw : S → ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) F)
    (block : ∀ g u (i j : Fin (t g) × D), i.1 ≠ j.1 → raw u g i j = 0)
    (H : ℝ) (hh : 0 ≤ H)
    (hrow : ∀ g i, groupRankHeight (F := F)
      (fun z => ∃ u k r, raw u g (i,k) (i,r) = z) H)
    (b : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ)
    (bad : ∀ g, FinitePlace F → Finset (Fin (t g)))
    (bad' : ∀ g, InfinitePlace F → Finset (Fin (t g)))
    (hc : ∀ g l, (bad g l).card ≤ c) (hc' : ∀ g l, (bad' g l).card ≤ c)
    (reg : ∀ g (l : FinitePlace F) u i, i ∉ bad g l → ∀ k r,
      max 1 (groupRankAbs l (raw u g (i,k) (i,r))) ≤ (2 : ℝ) ^ b l)
    (reg' : ∀ g (l : InfinitePlace F) u i, i ∉ bad' g l → ∀ k r,
      max 1 ‖l.embedding (raw u g (i,k) (i,r))‖ ≤ (2 : ℝ) ^ a l) :
    ∃ C : Matrix I I F, ∃ blocks : ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) F,
      C = sumGrid idx blocks ∧
      (∀ g, (1 - blocks g).rank ≤ c * Fintype.card D) ∧
      (1 - C).rank ≤ (∑ _g : G, c * Fintype.card D) ∧
      (∀ A : Matrix I I F, A - A * C = A * (1 - C)) ∧
      (∀ (l : FinitePlace F) (u : S) i j,
        groupRankAbs l ((sumGrid idx (raw u) * C) i j) ≤
          max (groupRankAbs l ((2 : F) ^ (⌈(T : ℝ) * H + Real.logb 2 ((Module.finrank ℚ F : ℝ) * Q484.Division.rootDiscr F)⌉₊ + 1)))⁻¹
            ((2 : ℝ) ^ b l * (groupRankAbs l ((T.factorial : F) ^ c))⁻¹)) ∧
      (∀ (l : InfinitePlace F) (u : S) i j,
        ‖l.embedding ((sumGrid idx (raw u) * C) i j)‖ ≤
          (2 : ℝ) ^ a l * (2 * (T : ℝ)) ^ (3*c+2)) := by
  obtain ⟨blocks, localRank, globalRank, finiteBound, infiniteBound⟩ :=
    n8CheckCommonRightCorrection fw T c hT ht idx raw block H hh hrow b a bad bad' hc hc' reg reg'
  refine ⟨sumGrid idx blocks, blocks, rfl, localRank, globalRank, ?_, finiteBound, infiniteBound⟩
  intro A
  rw [mul_sub, mul_one]

#print axioms n8CommonRightFactor
end Q484.Local
