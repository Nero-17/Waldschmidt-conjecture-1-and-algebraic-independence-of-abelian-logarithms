import Q484.HeightFull.ChosenGeneratorDelete
import Q484.HeightFull.ChosenBasisChange

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal
open scoped Classical
variable {I B : Type} [LinearOrder I] [Fintype I] [AddCommGroup B]
    {d N : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)

/-- One pure 2 by 2 block, with arbitrary ordering on the whole grid. -/
theorem rank61DeletePaper (π : Equiv.Perm G)
    (axis : (I ⊕ Fin 2) → Fin 2 → Fin d)
    (pair : ∀ i, axis i 0 ≠ axis i 1) :
    ∃ chart : Finset G, chart.card * N^2 ≤ (Fintype.card I + 2) * Fintype.card G ∧
      ∀ x ∉ chart, ∀ i, ((π x).toAdd (axis i 0),(π x).toAdd (axis i 1)) ≠ (0,0) := by
  choose t ht hx using fun i => chosenDeletePair π _ _ (pair i)
  refine ⟨Finset.univ.biUnion t,?_,?_⟩
  · refine (Nat.mul_le_mul_right _ Finset.card_biUnion_le).trans ?_
    rw [Finset.sum_mul]
    simp only [ht,Finset.sum_const,smul_eq_mul,Finset.card_univ,Fintype.card_sum,
      Fintype.card_fin,le_refl]
  · intro x hn i
    exact hx i x (fun h => hn (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩))

/-- Count each single frame separately, including the corresponding marked axes. -/
theorem rank61DeleteFrame (e : Fin d ≃ Col I (PairIndex I))
    (β : killedBy N B ≃+ ZMod N × ZMod N) (π : Equiv.Perm G)
    (side : Fin 2 → Fin 2 ⊕ Fin 2) :
    ∃ chart : Finset G, chart.card * N^2 ≤ (Fintype.card I + 2) * Fintype.card G ∧
      ∀ x ∉ chart, ∀ i : I ⊕ Fin 2,
        chosenGeneratorBase β ((π x).toAdd ∘ e.symm) (Sum.map id side i) ≠ 0 := by
  let s := (Finset.univ : Finset (I ⊕ Fin 2)).image (Sum.map (id : I → I) side)
  obtain ⟨chart,ht,hg⟩ := chosenGeneratorDelete e β π s
  refine ⟨chart,ht.trans (Nat.mul_le_mul_right _ ?_),?_⟩
  · simpa only [Finset.card_univ,Fintype.card_sum,Fintype.card_fin] using
      (Finset.card_image_le (f:=Sum.map (id : I → I) side) (s:=Finset.univ))
  · intro x hx i
    exact hg x hx _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

#print axioms rank61DeletePaper
#print axioms rank61DeleteFrame
end Q484.HeightGrid