import JMapBridgeU8SelectedRowsNormalizedGrid
import Q484.Local.WholeRank
import Q484.Local.Factorization
import Q484.Local.CorrectionSize

namespace Q484.Local
open NumberField Module Finset
open scoped NumberField Classical
noncomputable section

variable {F R D W : Type} [Field F] [NumberField F]
  [AddCommGroup R] [Fintype R] [DecidableEq R] [Fintype D] [DecidableEq D]

private theorem n9GridCombination {I K : Type} [Fintype I] [NormedField K]
    (σ : F →+* K) (π : Equiv.Perm I) (U : Matrix I I F) (A : W → Matrix I I F)
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (q : ℝ) (hq : 0 ≤ q)
    (place : ∀ u i j, ‖σ ((A u * U) i j)‖ ≤ q)
    (x : W → K) (s : Finset W) (hx : ∀ u ∈ s, ‖x u‖ ≤ 1) :
    ∀ i j, ‖((∑ u ∈ s, x u • (waveShear π (A u)).map σ) *
      (waveShear π U).map σ) i j‖ ≤ q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro i j
    simpa using hq
  | @insert u s hu ih =>
    intro i j
    have hm : (waveShear π (A u)).map σ * (waveShear π U).map σ =
        (waveShear π (A u * U)).map σ := by
      rw [← waveShear_mul]
      ext l k
      simp [Matrix.mul_apply, map_sum]
    rw [Finset.sum_insert hu, add_mul, Matrix.smul_mul, hm, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    refine (ultra _ _).trans (max_le ?_ (ih (fun w hw => hx w (by simp [hw])) i j))
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hx u (mem_insert_self _ _))).trans
      (place u (π i) (π j))

-- N9Minor, lines 953–1033. Instantiate idx, M and FW with the original jet grid.
-- Supply the sample expansion, patch embedding and the two raw bounds at each place.
-- Feed cols and B directly to N9Lift with inner index Fin E.rank, including rank zero.
set_option maxHeartbeats 4000000 in
theorem n9SelectedGridMinorFactors (fw : fullBallApproximation F)
    (S : Finset R) (c d : ℕ) (hT : 1 ≤ S.card) (_hd : 1 ≤ d) (hd : d^2 ≤ S.card)
    (rem : Finset R) (blocks : Finset (Finset R))
    (idx : R ≃ Σ g : ↥blocks ⊕ ↥rem, Fin (greedyWidth rem blocks g))
    (hr : rem.card * d < Fintype.card R)
    (hl : ∀ B : ↥blocks, S.card ≤ B.val.card * d)
    (width : ∀ g, greedyWidth rem blocks g ≤ S.card)
    (repr : ∀ g, ∃ (x : R) (emb : Fin (greedyWidth rem blocks g) ↪ ↥S),
      (∀ i, x + (emb i).val = idx.symm ⟨g,i⟩) ∧
      ∀ P : R → Prop, (∀ a, (S.filter fun y => ¬ P (a+y)).card ≤ c) →
        (univ.filter fun i : Fin (greedyWidth rem blocks g) => ¬ P (idx.symm ⟨g,i⟩)).card ≤ c)
    (M : W → R → Matrix D D F)
    (discard : ∀ u (r : ↥rem) i, M u (idx.symm ⟨.inr r,i⟩) = 0)
    (H : ℝ) (hh : 0 ≤ H)
    (row : ∀ r, groupRankHeight (F := F) (fun z => ∃ u k l, M u r k l = z) H)
    (good : FinitePlace F → R → Prop) (good' : InfinitePlace F → R → Prop)
    (small : ∀ v x, (S.filter fun y => ¬ good v (x+y)).card ≤ c)
    (small' : ∀ v x, (S.filter fun y => ¬ good' v (x+y)).card ≤ c)
    (b : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ)
    (reg : ∀ v u r, good v r → ∀ k l, max 1 (groupRankAbs v (M u r k l)) ≤ (2 : ℝ) ^ b v)
    (reg' : ∀ v u r, good' v r → ∀ k l, max 1 ‖v.embedding (M u r k l)‖ ≤ (2 : ℝ) ^ a v)
    (H₀ : ℝ) (hb : ∀ v, 0 ≤ b v) (ha : ∀ v, 0 ≤ a v)
    (total : ∀ s : Finset (FinitePlace F),
      (∑ v ∈ s, groupRankDegree v / finrank ℚ F * b v) +
        (∑ v : InfinitePlace F, (v.mult : ℝ) / finrank ℚ F * a v) ≤ H₀)
    {K : Type} [NormedField K] :
    let T := S.card
    let N := ⌈(T : ℝ) * H + Real.logb 2 ((finrank ℚ F : ℝ) * Q484.Division.rootDiscr F)⌉₊ + 1
    ∃ C : Matrix (R × D) (R × D) F,
      (1 - C).rank * d ≤ 2 * c * Fintype.card (R × D) ∧
      ∀ (v : FinitePlace F) (σ : F →+* K) (π : Equiv.Perm (R × D))
        (L original sample : Matrix (R × D) (R × D) K)
        (s : Finset W) (x : W → K) (H₃ : ℝ),
        (∀ z, ‖σ z‖ ≤ groupRankAbs v z) →
        (∀ y z : K, ‖y + z‖ ≤ max ‖y‖ ‖z‖) →
        (∀ u ∈ s, ‖x u‖ ≤ 1) →
        sample = (∑ u ∈ s, x u • (waveShear π (u8RowMatrix (M u))).map σ) →
        b v + N + c * Real.logb 2 T.factorial ≤ H₃ →
        (∀ i j, ‖L i j‖ ≤ (2 : ℝ) ^ H₃) →
        (∀ i j, ‖(original - sample) i j‖ ≤ (2 : ℝ) ^ H₃) →
        let E := L - original + sample * (1 - (waveShear π C).map σ)
        E.rank * d ≤ (L - original).rank * d + 2 * c * Fintype.card (R × D) ∧
        ∃ (cols : Fin E.rank → R × D) (B : Matrix (Fin E.rank) (R × D) K),
          E = E.submatrix id cols * B ∧
          (∀ i j, ‖E.submatrix id cols i j‖ ≤ (2 : ℝ) ^ H₃) ∧
          ∀ i j, ‖B i j‖ ≤ 1 := by
  intro T N
  obtain ⟨_, _, _, _, C, _, _, _, loss, _, places, _⟩ :=
    u8SelectedRowsNormalizedGrid fw S c d hT _hd hd rem blocks idx hr hl width repr
      M discard H hh row good good' small small' b a reg reg' H₀ hb ha total
  refine ⟨C, loss, ?_⟩
  intro v σ π L original sample s x H₃ compat ultra hx expansion hcost hL ht E
  constructor
  · have he : 1 - (waveShear π C).map σ =
        ((1 - C : Matrix (R × D) (R × D) F).map σ).submatrix π π := by
      ext i j
      simp [waveShear, Matrix.one_apply, apply_ite σ]
    have bound : E.rank ≤ (L - original).rank + (1 - C).rank := by
      unfold E
      refine (Q484.Tensor.rankSumBound _ _).trans (Nat.add_le_add le_rfl
        ((Matrix.rank_mul_le_right _ _).trans ?_))
      rw [he, Matrix.rank_submatrix]
      exact wave_rank_scalar _ _
    exact (Nat.mul_le_mul_right d bound).trans (by rw [Nat.add_mul]; exact Nat.add_le_add le_rfl loss)
  · have corr : ∀ i j, ‖(sample * (waveShear π C).map σ) i j‖ ≤ (2 : ℝ) ^ H₃ := by
      rw [expansion]
      refine n9GridCombination σ π C (fun u => u8RowMatrix (M u)) ultra ((2 : ℝ) ^ H₃) (by positivity)
        ?_ x s hx
      intro u i j
      exact (compat _).trans ((places v u i j).trans (Real.rpow_le_rpow_of_exponent_le
        (by norm_num) hcost))
    have size := correction_size ultra L original sample ((waveShear π C).map σ)
      _ hL corr ht
    obtain ⟨r, col, hd'⟩ := exists_rank_minor E
    cases isEmpty_or_nonempty (R × D) with
    | inl hempty =>
      letI := hempty
      obtain ⟨B, fact, unit⟩ := fullMinorFactorization E r col (by simp) hd'
        (fun _ j => isEmptyElim j)
      exact ⟨col, B, fact, fun i j => size i (col j), unit⟩
    | inr hne =>
      letI := hne
      obtain ⟨cols, B, fact, unit⟩ := maximumMinorFactorization E (by simp) r col hd'
      exact ⟨cols, B, fact, fun i j => size i (cols j), unit⟩

end
end Q484.Local
