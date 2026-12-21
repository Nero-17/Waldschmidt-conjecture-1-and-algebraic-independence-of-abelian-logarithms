import JTreeGrowth

namespace Q484.Unnumbered20
open Q484.Tensor Q484.Stopping Filter Asymptotics Real

private theorem fw_map_sup_index {G : Type*} [AddCommGroup G] [Finite G]
    (S T : AddSubgroup G) (g : G ≃+ G) {m : ℕ} (hm : S.index = m) :
    (S.map g.toAddMonoidHom ⊔ T).index ≤ m := by
  have hi : (S.map (g : G →+ G)).index = m := by
    rw [AddSubgroup.index_map_equiv, hm]
  have hpos : 0 < S.index := by
    change 0 < Nat.card (G ⧸ S)
    exact Nat.card_pos
  have hdiv := AddSubgroup.index_dvd_of_le
    (show S.map g.toAddMonoidHom ≤ S.map g.toAddMonoidHom ⊔ T from le_sup_left)
  exact Nat.le_of_dvd (hm ▸ hpos) (hdiv.trans (dvd_of_eq hi))

theorem fw_actual_subpower {κ : Type} [Fintype κ] [DecidableEq κ]
    {ι : Type*} {l : Filter ι} {m : ι → ℕ} {z H : ι → ℤ}
    (p : ∀ i, SmallNode κ (m i) (z i) (H i)) {D : ι → ℝ}
    (hD : ∀ᶠ i in l, 1 < D i)
    (hd : ∀ᶠ i in l, D i ≤ (((p i).S.map (p i).g.toAddMonoidHom ⊔ (p i).T).index : ℝ))
    (hB : (fun i => log ((p i).B : ℝ)) =o[l] (fun i => log (D i)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ e : ℕ, e ≤ 9 →
      1 ≤ ((p i).B : ℝ)^e ∧ ((p i).B : ℝ)^e ≤ (m i : ℝ) ^ ε := by
  refine fw_subpower_growth p hD hd (Eventually.of_forall fun i => ?_) hB ε hε
  let x := p i
  letI : NeZero x.N := x.hn
  exact fw_map_sup_index x.S x.T x.g x.hm

#print axioms fw_actual_subpower
end Q484.Unnumbered20
