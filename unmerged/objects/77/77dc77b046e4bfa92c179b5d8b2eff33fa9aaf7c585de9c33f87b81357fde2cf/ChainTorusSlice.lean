import Q484.JointCrystal.ManyNodeSampleReceive
import Q484.JointCrystal.CurveBoxChartPoints
import Q484.HeightFull.HpSlopeWindow
import Q484.HeightFull.MarkedReceiveWindow
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection Q484.Height.MarkedUnit Q484.Crystal Finset
open scoped Classical
set_option maxHeartbeats 2200000
variable {I J V B F L : Type} [Fintype I] [DecidableEq I] {K : I → Type} [∀ i, Fintype (K i)]
    [AddCommGroup B] [Field F] [NormedField L] {d N : ℕ} [NeZero N]
    (idx : Fin d ≃ Col I J)
local notation "Vec" => (Fin 2 → ZMod N)
local notation "Grid" => (Fin d → ZMod N)
local notation "Idx" => (I ⊕ (Bool × Fin 2))

theorem chainTorusSlice (β : killedBy N B ≃+ ZMod N × ZMod N)
    (base : Grid → I → B) (start : I → ZMod N → B) (perm : I → Equiv.Perm Vec)
    (row : ∀ y i, base y i = start i (y (idx.symm .scalar)) +
      curveBoxTorsion β (perm i (curveBoxPair idx (.inl i) y)))
    (mark : ∀ i, K i → B) (aux : ∀ i, K i → Fin 3 → B)
    (bound : V → B → Prop)
    (disk : ∀ v Y (window : Finset B), ∃ bad : Finset Vec, bad.card ≤ window.card ∧
       ∀ z ∉ bad, ∀ a ∈ window, bound v (Y + curveBoxTorsion β z + a)) :
    ∃ bad : V → CurveBoxBlock I → ZMod N → Finset Vec,
      (∀ v b r, (bad v b r).card ≤ 15 * ∑ i, Fintype.card (K i)) ∧
      ∀ v y i, curveBoxPair idx (.inl i) y ∉ bad v (.inl i) (y (idx.symm .scalar)) →
        ∀ k, ∀ a ∈ slopeWindow (mark i k) (aux i k), bound v (base y i + a) := by
  let win := fun i => univ.biUnion fun k => slopeWindow (mark i k) (aux i k)
  choose bad card good using fun v i r => disk v (start i r) (win i)
  let out : V → CurveBoxBlock I → ZMod N → Finset Vec :=
    fun v b r => Sum.elim (fun i => (bad v i r).map (perm i).symm.toEmbedding) (fun _ => ∅) b
  refine ⟨out,?_,?_⟩
  · rintro v (i|j) r
    · change ((bad v i r).map (perm i).symm.toEmbedding).card ≤ _
      rw [card_map]
      refine (card v i r).trans (card_biUnion_le.trans ?_)
      calc
        _ ≤ ∑ _k : K i, 15 := sum_le_sum fun k _ => hpSlopeCard _ _
        _ = 15 * Fintype.card (K i) := by simp [Nat.mul_comm]
        _ ≤ _ := Nat.mul_le_mul_left 15 (single_le_sum (f := fun i => Fintype.card (K i))
          (fun _ _ => Nat.zero_le _) (mem_univ i))
    · exact Nat.zero_le _
  · intro v y i h k a ha
    rw [row]
    refine good v i _ _ ?_ a (mem_biUnion.mpr ⟨k,mem_univ _,ha⟩)
    intro hm
    exact h (mem_map.mpr ⟨_,hm,(perm i).symm_apply_apply _⟩)

#print axioms chainTorusSlice
end Q484.JointCrystal

