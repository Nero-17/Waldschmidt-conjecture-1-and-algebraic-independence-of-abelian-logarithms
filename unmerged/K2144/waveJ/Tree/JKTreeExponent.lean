import JTreeGrowth

namespace Q484.Unnumbered20
open Q484.Tensor Q484.Stopping Filter Asymptotics Real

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
  have hi : (x.S.map x.g.toAddMonoidHom).index = m i := by
    change (x.S.map (x.g : _ →+ _)).index = m i
    rw [AddSubgroup.index_map_equiv, x.hm]
  have hpos : 0 < x.S.index := by
    change 0 < Nat.card (_ ⧸ x.S)
    exact Nat.card_pos
  have hdiv := AddSubgroup.index_dvd_of_le
    (show x.S.map x.g.toAddMonoidHom ≤ x.S.map x.g.toAddMonoidHom ⊔ x.T from le_sup_left)
  rw [hi] at hdiv
  exact Nat.le_of_dvd (x.hm ▸ hpos) hdiv

#print axioms fw_actual_subpower
end Q484.Unnumbered20
