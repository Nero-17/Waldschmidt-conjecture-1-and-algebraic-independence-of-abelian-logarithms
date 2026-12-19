import Q484.HeightFull.Rank61SingleSample

namespace Q484.HeightGrid
open Q484.Height Finset
open scoped Classical
variable {I J : Type} [Fintype I] {d N p c : ℕ} [NeZero N]
    (e : Fin d ≃ SingleCol I J) (f : Fin (p^2) ↪ ZMod N × ZMod N)

theorem rank61SingleSampleFees {V : Type}
    (bad : V → I ⊕ Fin 2 → ZMod N → Finset (ZMod N × ZMod N))
    (hc : ∀ l r, ∑ b, (bad l b r).card ≤ c)
    (except : V → Finset (Fin d → ZMod N))
    (h : ∀ l y, rank61SingleKeep e (bad l) y → y ∉ except l) :
    ∀ l x, ((univ.map (rank61SingleSample e f)).filter fun y => x + y ∈ except l).card ≤ c := by
  intro l x
  suffices ∀ good : (Fin d → ZMod N) → Prop,
      (∀ y, rank61SingleKeep e (bad l) y → good y) →
      (∀ y, good y → y ∉ except l) →
      ((univ.map (rank61SingleSample e f)).filter fun y => x + y ∈ except l).card ≤ c from
    this (fun y => y ∉ except l) (h l) (fun _ hy => hy)
  intro good hgood avoid
  have bound := rank61SingleSample_value e f (bad l) (hc l) x good hgood
  let cut := univ.filter fun t => ¬good (x + rank61SingleSample e f t)
  refine le_trans (card_le_card (t := cut.map (rank61SingleSample e f)) ?_) ?_
  · intro y hy
    obtain ⟨hm, hb⟩ := mem_filter.mp hy
    obtain ⟨t, ht, rfl⟩ := mem_map.mp hm
    exact mem_map.mpr ⟨t, mem_filter.mpr ⟨ht, fun hn => avoid _ hn hb⟩, rfl⟩
  · rw [card_map]
    exact bound

theorem rank61SingleSampleFees_size (hp : 0 < p) :
    (univ.map (rank61SingleSample e f)).Nonempty ∧
      (univ.map (rank61SingleSample e f)).card = p^2 := by
  have hc : (univ.map (rank61SingleSample e f)).card = p^2 := by
    rw [card_map, card_univ, Fintype.card_fin]
  exact ⟨card_pos.mp (by rw [hc]; exact pow_pos hp 2), hc⟩

#print axioms rank61SingleSampleFees
end Q484.HeightGrid
