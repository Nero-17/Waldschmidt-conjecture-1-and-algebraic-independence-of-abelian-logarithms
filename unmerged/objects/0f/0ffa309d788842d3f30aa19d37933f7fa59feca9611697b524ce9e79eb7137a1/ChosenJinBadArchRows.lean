import Q484.HeightFull.ChosenJinBadArch
namespace Q484.HeightFull
open Q484.Height Q484.Crystal Q484.JointCrystal Q484.Local Finset NumberField
open scoped Classical
set_option maxHeartbeats 2500000
noncomputable section
variable {N d : ℕ} [NeZero N] {F : Type} [Field F] [NumberField F]
    {I A B : Type} [LinearOrder I] [Fintype I] [AddCommGroup A] [AddCommGroup B]
    (idx : Fin d ≃ Col I (PairIndex I))
    (β₀ : killedBy N B ≃+ ZMod N × ZMod N) (β : killedBy N A ≃+ ZMod N × ZMod N)
    (X₀ : B → F) (X : A → F) (v : InfinitePlace F) (C : ℝ) (Q : I → A)
local notation "Vec" => (Fin 2 → ZMod N)
local notation "Blk" => CurveBoxBlock I
local notation "Grid" => (Fin d → ZMod N)

def chosenJinBadBlocks (b : Blk) (r : ZMod N) : Finset Vec :=
  match b with
  | .inl i => (chosenJinBadVec β X v C (r.val • Q i)).map (Equiv.neg Vec).toEmbedding
  | .inr (.inl _) => chosenJinBadVec β X v C 0
  | .inr (.inr _) => chosenJinBadVec β₀ X₀ v C 0

theorem chosenJinBadBlocksCard
    (h₀ : ∀ x, (chosenJinBadVec β₀ X₀ v C x).card ≤ 1)
    (h : ∀ x, (chosenJinBadVec β X v C x).card ≤ 1)
    (b : Blk) (r : ZMod N) :
    (chosenJinBadBlocks β₀ β X₀ X v C Q b r).card ≤ 1 := by
  rcases b with i | (i | i)
  · simp only [chosenJinBadBlocks,card_map]; exact h _
  · exact h _
  · exact h₀ _

def chosenJinBadArch (v : InfinitePlace F) (C : ℝ) (Q : I → A) : Finset Grid :=
  univ.filter fun y => ¬ curveBoxChartKeep idx (chosenJinBadBlocks β₀ β X₀ X v C Q) y

theorem chosenJinBadArchGood (y : Grid) (hy : y ∉ chosenJinBadArch idx β₀ β X₀ X v C Q) :
    (∀ i, let t := curveBoxMarkedPoint β Q i (y (idx.symm .scalar)) (curveBoxPair idx (.inl i) y)
          t ≠ 0 ∧ ‖v.embedding (X t)‖ ≤ C*N^2) ∧
    (∀ i, let t := curveBoxTorsion β (curveBoxPair idx (.inr (.inl i)) y)
          t ≠ 0 ∧ ‖v.embedding (X t)‖ ≤ C*N^2) ∧
    (∀ i, let t := curveBoxTorsion β₀ (curveBoxPair idx (.inr (.inr i)) y)
          t ≠ 0 ∧ ‖v.embedding (X₀ t)‖ ≤ C*N^2) := by
  have keep : curveBoxChartKeep idx (chosenJinBadBlocks β₀ β X₀ X v C Q) y :=
    of_not_not (fun hn => hy (mem_filter.mpr ⟨mem_univ _,hn⟩))
  refine ⟨?_,?_,?_⟩
  · intro i
    by_contra hn
    apply keep (.inl i)
    exact mem_map.mpr ⟨-curveBoxPair idx (.inl i) y,mem_filter.mpr ⟨mem_univ _,hn⟩,
      neg_neg _⟩
  · intro i
    have ht := keep (.inr (.inl i))
    simpa [chosenJinBadBlocks,chosenJinBadVec] using ht
  · intro i
    have ht := keep (.inr (.inr i))
    simpa [chosenJinBadBlocks,chosenJinBadVec] using ht

theorem chosenJinBadArchSample
    (h₀ : ∀ x, (chosenJinBadVec β₀ X₀ v C x).card ≤ 1)
    (h : ∀ x, (chosenJinBadVec β X v C x).card ≤ 1)
    {P : Type} [Fintype P] [DecidableEq P] (f : P → Blk → Vec)
    (hf : ∀ b, Function.Injective (fun t => f t b)) (x : Grid) :
    ((univ.image fun t => curveSampleEmbed idx (f t)).filter
      fun y => x+y ∈ chosenJinBadArch idx β₀ β X₀ X v C Q).card ≤ Fintype.card Blk := by
  let bad := chosenJinBadBlocks β₀ β X₀ X v C Q
  have count (r : ZMod N) : ∑ b, (bad b r).card ≤ Fintype.card Blk :=
    (sum_le_sum (s:=univ) (fun b _ => chosenJinBadBlocksCard β₀ β X₀ X v C Q h₀ h b r)).trans (by simp)
  have hb := manySampleDiagonal_bad idx f hf bad count x
  refine le_trans (card_le_card ?_) (card_image_le (f:=fun t => curveSampleEmbed idx (f t)) |>.trans hb)
  intro y hy
  obtain ⟨ht,hm⟩ := mem_filter.mp hy
  obtain ⟨t,_,rfl⟩ := mem_image.mp ht
  exact mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hm).2⟩,rfl⟩

#print axioms chosenJinBadArchGood
#print axioms chosenJinBadArchSample
end
end Q484.HeightFull
