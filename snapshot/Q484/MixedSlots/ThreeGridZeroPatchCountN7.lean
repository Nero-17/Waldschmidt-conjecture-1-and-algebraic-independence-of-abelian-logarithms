import Q484.MixedSlots.ThreeShiftLedgerIrregularN7
import Q484.MixedFull.ProductJet

namespace Q484.Crystal.NeroFirstCopy
open Q484.MixedSlots Q484.Smooth Q484.Arch Q484.Local Q484.Mixed
open scoped Classical

theorem threeGridZeroPatchCountN7 {ι V : Type} [Fintype ι] {N d : ℕ} [NeZero N]
    (slot : ι → Fin 2 ↪ Fin d)
    (perm : V → Equiv.Perm (Multiplicative (Fin d → ZMod N)))
    (bad : V → Finset (Multiplicative (Fin d → ZMod N)))
    (hit : V → ι → ZMod N × ZMod N → Prop)
    (unique : ∀ v i p q, hit v i p → hit v i q → p = q)
    (cover : ∀ v x, x ∈ bad v → ∃ i,
      hit v i ((perm v x).toAdd (slot i 0), (perm v x).toAdd (slot i 1))) :
    ∀ v, (bad v).card ≤
      Fintype.card ι * Fintype.card (Multiplicative (Fin d → ZMod N)) / N^2 := by
  intro v
  let G := Multiplicative (Fin d → ZMod N)
  choose center hc using show ∀ i, ∃ p, ∀ q, hit v i q → q = p from by
    intro i
    by_cases h : ∃ p, hit v i p
    · obtain ⟨p,hp⟩ := h
      exact ⟨p,fun q hq => unique v i q p hq hp⟩
    · exact ⟨0,fun q hq => (h ⟨q,hq⟩).elim⟩
  let fiber := fun i => Finset.univ.filter fun x : G =>
    (x.toAdd (slot i 0), x.toAdd (slot i 1)) = center i
  have sub : (bad v).image (perm v) ⊆ Finset.univ.biUnion fiber := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨i,hi⟩ := cover v x hx
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc i _ hi⟩⟩
  have h := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (perm v).injective] at h
  apply (Nat.le_div_iff_mul_le (pow_pos (NeZero.pos N) 2)).mpr
  refine (Nat.mul_le_mul_right _ (h.trans Finset.card_biUnion_le)).trans ?_
  rw [Finset.sum_mul]
  simp [fiber,G,threeShiftLedgerFiberN7]

theorem threeGridZeroPatchFeeN7 {I G : Type} [Fintype I] [Fintype G]
    {N r fee : ℕ} [NeZero N] (size : Fintype.card I * r^31 ≤ fee * N^2) :
    (Fintype.card I * Fintype.card G / N^2) * r^31 ≤ fee * Fintype.card G := by
  apply le_of_mul_le_mul_right _ (pow_pos (NeZero.pos N) 2)
  rw [mul_right_comm _ (r^31), mul_right_comm fee]
  exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans
    (by rw [mul_right_comm]; exact Nat.mul_le_mul_right _ size)

theorem threeGridZeroPatchUnionN7 {ι V : Type} [Fintype ι] {N d : ℕ} [NeZero N]
    (J : ℕ) (slot : ι → Fin 2 ↪ Fin d)
    (perm : V → Equiv.Perm (Multiplicative (Fin d → ZMod N)))
    (hit : V → ι → ZMod N × ZMod N → Prop)
    (unique : ∀ v i p q, hit v i p → hit v i q → p = q)
    {r fee : ℕ} (size : Fintype.card ι * r^31 ≤ fee * N^2) :
    let G := Multiplicative (Fin d → ZMod N)
    let c := Fintype.card ι * Fintype.card G / N^2
    ∃ bad : V → Finset G,
      (∀ v x, x ∈ bad v ↔ ∃ i,
        hit v i ((perm v x).toAdd (slot i 0), (perm v x).toAdd (slot i 1))) ∧
      (∀ v, (bad v).card ≤ c) ∧
      (Fintype.card (JetIndex d J) * c) * r^31 ≤ fee * Fintype.card (JetIndex d J × G) := by
  intro G c
  let bad := fun v : V => Finset.univ.filter fun x : G => ∃ i,
    hit v i ((perm v x).toAdd (slot i 0), (perm v x).toAdd (slot i 1))
  have mem (v : V) (x : G) : x ∈ bad v ↔ ∃ i,
      hit v i ((perm v x).toAdd (slot i 0), (perm v x).toAdd (slot i 1)) := by
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨bad, mem, threeGridZeroPatchCountN7 slot perm bad hit unique
    (fun v x => (mem v x).mp), ?_⟩
  rw [Fintype.card_prod, mul_assoc, mul_left_comm fee]
  exact Nat.mul_le_mul_left _ (threeGridZeroPatchFeeN7 (I:=ι) (G:=G) (N:=N) size)

#print axioms threeGridZeroPatchUnionN7
#print axioms threeGridZeroPatchCountN7
#print axioms threeGridZeroPatchFeeN7
end Q484.Crystal.NeroFirstCopy
