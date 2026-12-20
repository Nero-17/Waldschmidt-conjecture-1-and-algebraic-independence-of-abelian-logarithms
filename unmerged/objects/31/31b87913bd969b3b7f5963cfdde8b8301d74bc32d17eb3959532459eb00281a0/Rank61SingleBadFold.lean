import Q484.HeightFull.Rank61SingleSample
import Q484.JointCrystal.CurveBoxChart

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.JointCrystal Finset
open scoped Classical
noncomputable section
variable {I J : Type} {N d D : ℕ} [NeZero N]

def rank61PairCoords (N : ℕ) : (Fin 2 → ZMod N) ≃ (ZMod N × ZMod N) where
  toFun a := (a 0,a 1)
  invFun p := ![p.1,p.2]
  left_inv a := by funext i; fin_cases i <;> rfl
  right_inv p := rfl

private theorem rank61PairCoords_apply (a : Fin 2 → ZMod N) :
    (rank61PairCoords N).toEmbedding a = (a 0,a 1) := rfl

def rank61SingleBadFold (bad : CurveBoxBlock I → ZMod N → Finset (Fin 2 → ZMod N))
    (b : I ⊕ Fin 2) (r : ZMod N) : Finset (ZMod N × ZMod N) :=
  match b with
  | .inl i => (bad (.inl i) r).map (rank61PairCoords N).toEmbedding
  | .inr j => (bad (.inr (.inl j)) r ∪ bad (.inr (.inr j)) r).map
      (rank61PairCoords N).toEmbedding

theorem rank61SingleBadFold_card [Fintype I]
    (bad : CurveBoxBlock I → ZMod N → Finset (Fin 2 → ZMod N)) (r : ZMod N) :
    ∑ b, (rank61SingleBadFold bad b r).card ≤ ∑ b, (bad b r).card := by
  simp only [CurveBoxBlock, Fintype.sum_sum_type, rank61SingleBadFold, card_map]
  apply Nat.add_le_add_left
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => Finset.card_union_le _ _

theorem rank61SingleBadFold_keep [Fintype I] (e : Fin d ≃ SingleCol I J)
    (f : Fin D ≃ Col I J) (bad : CurveBoxBlock I → ZMod N → Finset (Fin 2 → ZMod N))
    (x : Fin d → ZMod N) (hx : rank61SingleKeep e (rank61SingleBadFold bad) x) :
    curveBoxChartKeep f bad (x ∘ e.symm ∘ collapseCol ∘ f) := by
  intro b hb
  simp only [Function.comp_apply, Equiv.apply_symm_apply, collapseCol] at hb
  rcases b with i | (j | j)
  · apply hx (.inl i)
    refine Finset.mem_map.mpr ⟨_,hb,?_⟩
    rw [rank61PairCoords_apply]
    simp [curveBoxPair,curveBoxColumn,collapseCol,rank61SingleSamplePair]
  · apply hx (.inr j)
    refine Finset.mem_map.mpr ⟨_,Finset.mem_union_left _ hb,?_⟩
    rw [rank61PairCoords_apply]
    simp [curveBoxPair,curveBoxColumn,collapseCol,rank61SingleSamplePair]
  · apply hx (.inr j)
    refine Finset.mem_map.mpr ⟨_,Finset.mem_union_right _ hb,?_⟩
    rw [rank61PairCoords_apply]
    simp [curveBoxPair,curveBoxColumn,collapseCol,rank61SingleSamplePair]

#print axioms rank61SingleBadFold_card
#print axioms rank61SingleBadFold_keep
end
end Q484.HeightGrid
