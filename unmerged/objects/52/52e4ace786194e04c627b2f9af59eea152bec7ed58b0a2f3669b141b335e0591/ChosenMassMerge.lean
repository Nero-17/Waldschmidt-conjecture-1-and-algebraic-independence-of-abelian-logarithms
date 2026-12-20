import Q484.HeightFull.ChosenMassAlpha

namespace Q484.ReceivingFull

noncomputable def chosenArchCost (V : Type) [Fintype V] (D : ℕ)
    (polyArch a b c d : ℝ) : ℝ :=
  max ((D*2:ℕ):ℝ) (a + b * Fintype.card V + max polyArch c + 1 + d * D)

theorem chosen_mass_merge {Y V : Type} [Fintype Y] [Fintype V]
    {D factor : ℕ} {polyArch archLift a b c d : ℝ}
    (hy : (Fintype.card Y : ℝ) ≤ (2:ℝ)^a)
    (hb : (D:ℝ)+1 ≤ (2:ℝ)^b)
    (hc : archLift ≤ (2:ℝ)^c)
    (hd : max 1 (3*(factor:ℝ)) ≤ (2:ℝ)^d) :
    ((D*2:ℕ):ℝ) ≤ chosenArchCost V D polyArch a b c d ∧
    (Fintype.card Y:ℝ) * (((D:ℝ)+1)^Fintype.card V *
      ((2:ℝ)^polyArch + archLift) * (max 1 (3*(factor:ℝ)))^D) ≤
    (2:ℝ)^(chosenArchCost V D polyArch a b c d) := by
  unfold chosenArchCost
  exact ⟨le_max_left _ _, (chosen_mass_alpha (V:=V) (polyArch:=polyArch) hy hb hc hd).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_right _ _))⟩

#print axioms chosen_mass_merge
end Q484.ReceivingFull
