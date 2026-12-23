import JMapSevenU8TwoRowSelection
import JMapSevenU8NormalizedCommonCost
import Q484.Local.GridBlocks

namespace Q484.Local
open NumberField Module Finset
open scoped NumberField Classical
noncomputable section

variable {F R D W : Type} [Field F] [NumberField F]
  [AddCommGroup R] [Fintype R] [DecidableEq R] [Fintype D] [DecidableEq D]

def u8RowMatrix (M : R → Matrix D D F) : Matrix (R × D) (R × D) F :=
  Matrix.of fun i j => if i.1 = j.1 then M j.1 i.2 j.2 else 0

/- U8 at lines 944–949. Destructure the U8BlockIndex returned for the chosen
sample by u8TwoRowSelection at d. Pass its rem, blocks, idx, hr, hl, width,
repr unchanged, before choosing any tests. For two families on the same
sample these witnesses may be reused. Apply this lemma separately to each
grid. U8 must still supply FW, the scaled jet coefficient rows M (zero on
discarded rows), their joint heights and the local good-row and budget
estimates. The common correction below is for all coefficients of this grid. -/
set_option maxHeartbeats 4000000 in
theorem u8SelectedRowsNormalizedGrid (fw : fullBallApproximation F)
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
        (∑ v : InfinitePlace F, (v.mult : ℝ) / finrank ℚ F * a v) ≤ H₀) :
    let T := S.card
    let B := ⌈(T : ℝ) * H + Real.logb 2 ((finrank ℚ F : ℝ) * Q484.Division.rootDiscr F)⌉₊ + 1
    let t := greedyWidth rem blocks
    let bad := fun g v => univ.filter fun i : Fin (t g) => ¬ good v (idx.symm ⟨g,i⟩)
    let bad' := fun g v => univ.filter fun i : Fin (t g) => ¬ good' v (idx.symm ⟨g,i⟩)
    let raw := fun u g => Matrix.of fun i j : Fin (t g) × D =>
      if i.1 = j.1 then M u (idx.symm ⟨g,j.1⟩) i.2 j.2 else 0
    let A := fun u => u8RowMatrix (M u)
    (∀ g v, (bad g v).card ≤ c) ∧ (∀ g v, (bad' g v).card ≤ c) ∧
    (∀ u, A u = sumGrid (gridBlockIndex idx D) (raw u)) ∧
    (∀ u (r : ↥rem), raw u (.inr r) = 0) ∧
    ∃ C : Matrix (R × D) (R × D) F, ∃ P : ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) F,
      C = sumGrid (gridBlockIndex idx D) P ∧
      (∀ g, (1 - P g).rank ≤ c * Fintype.card D) ∧
      (1 - C).rank * d ≤ 2 * c * Fintype.card (R × D) ∧
      groupRankHeight (F := F) (fun z => ∃ u i j, (A u * C) i j = z)
        (H₀ + B + c * Real.logb 2 T.factorial + ((3*c+2 : ℕ) : ℝ) * Real.logb 2 (2 * T)) ∧
      (∀ (v : FinitePlace F) u i j, groupRankAbs v ((A u * C) i j) ≤
        (2 : ℝ) ^ (b v + B + c * Real.logb 2 T.factorial)) ∧
      ∀ (s : Finset W) (x : W → F),
        ((∑ u ∈ s, x u • A u) - ∑ u ∈ s, x u • (A u * C)).rank * d ≤
          2 * c * Fintype.card (R × D) := by
  intro T B t bad bad' raw A
  have hc (g v) : (bad g v).card ≤ c := by
    obtain ⟨_,_,_,test⟩ := repr g
    exact test (good v) (small v)
  have hc' (g v) : (bad' g v).card ≤ c := by
    obtain ⟨_,_,_,test⟩ := repr g
    exact test (good' v) (small' v)
  have reorder (u : W) : A u = sumGrid (gridBlockIndex idx D) (raw u) :=
    gridPointBlocks idx (fun r k l => M u r k l)
  refine ⟨hc,hc',reorder,?_,?_⟩
  · intro u r
    ext i j : 2
    simp [raw,discard]
  have block : ∀ g u (i j : Fin (t g) × D), i.1 ≠ j.1 → raw u g i j = 0 := by
    intro g u i j hij
    simp [raw,hij]
  have hrow : ∀ g i, groupRankHeight (F := F)
      (fun z => ∃ u k l, raw u g (i,k) (i,l) = z) H := by
    intro g i
    simpa [raw] using row (idx.symm ⟨g,i⟩)
  have localF : ∀ g v u i, i ∉ bad g v → ∀ k l,
      max 1 (groupRankAbs v (raw u g (i,k) (i,l))) ≤ (2 : ℝ) ^ b v := by
    intro g v u i hi k l
    have ok : good v (idx.symm ⟨g,i⟩) := by simpa [bad] using hi
    simpa [raw] using reg v u _ ok k l
  have localA : ∀ g (v : InfinitePlace F) u i, i ∉ bad' g v → ∀ k l,
      max 1 ‖v.embedding (raw u g (i,k) (i,l))‖ ≤ (2 : ℝ) ^ a v := by
    intro g v u i hi k l
    have ok : good' v (idx.symm ⟨g,i⟩) := by simpa [bad'] using hi
    simpa [raw] using reg' v u _ ok k l
  obtain ⟨C,P,eq,rk,loss,height,places,special⟩ :=
    u8NormalizedCommonCost fw T c hT width (gridBlockIndex idx D) raw block H hh hrow
      b a bad bad' hc hc' localF localA H₀ hb ha total
  have scale (n : ℕ) (hn : n ≤ ∑ _g : ↥blocks ⊕ ↥rem, c * Fintype.card D) :
      n * d ≤ 2 * c * Fintype.card (R × D) := by
    rw [Fintype.card_prod]
    exact (Nat.mul_le_mul_right d hn).trans (greedy_rank_cost rem blocks idx T d hd hr hl c D)
  refine ⟨C,P,eq,rk,scale _ loss,?_,?_,?_⟩
  · simp_rw [reorder]
    exact height
  · intro v u i j
    rw [reorder]
    exact places v u i j
  · intro s x
    simp_rw [reorder]
    exact scale _ (special s x)

#print axioms u8SelectedRowsNormalizedGrid
end
end Q484.Local
