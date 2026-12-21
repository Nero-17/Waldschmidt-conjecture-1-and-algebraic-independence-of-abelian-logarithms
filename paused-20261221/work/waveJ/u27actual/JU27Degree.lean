import Q484.Unnumbered20.FWScaleNext

namespace Q484.Unnumbered20
open Q484.Tensor Q484.Stopping Filter

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem ju27DegreeDvd {m : ℕ} {z H : ℤ} (p : SmallNode κ m z H) :
    (p.S.map p.g.toAddMonoidHom ⊔ p.T).index ∣ m := by
  have hi : (p.S.map p.g.toAddMonoidHom).index = m := by
    exact (p.S.index_map_equiv p.g).trans p.hm
  exact (AddSubgroup.index_dvd_of_le
    (show p.S.map p.g.toAddMonoidHom ≤ p.S.map p.g.toAddMonoidHom ⊔ p.T
      from le_sup_left)).trans (dvd_of_eq hi)

theorem ju27Degree {m : ℕ} {z H : ℤ} (p : SmallNode κ m z H) :
    (p.S.map p.g.toAddMonoidHom ⊔ p.T).index ≤ m := by
  letI : NeZero p.N := p.hn
  apply Nat.le_of_dvd _ (ju27DegreeDvd p)
  rw [← p.hm]
  change 0 < Nat.card (_ ⧸ p.S)
  exact Nat.card_pos

theorem ju27ScaleBound {ι : Type*} {l : Filter ι} {m : ι → ℕ} {z H : ι → ℤ}
    (p : ∀ i, SmallNode κ (m i) (z i) (H i)) {D : ι → ℝ}
    (hd : ∀ᶠ i in l, D i ≤ (((p i).S.map (p i).g.toAddMonoidHom ⊔ (p i).T).index : ℝ)) :
    ∀ᶠ i in l, D i ≤ (m i : ℝ) := by
  filter_upwards [hd] with i hi
  exact hi.trans (by exact_mod_cast ju27Degree (p i))

#print axioms ju27ScaleBound
end Q484.Unnumbered20
