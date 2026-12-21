import Q484.Unnumbered20.FWScaleNext

namespace Q484.Unnumbered20
open Q484.Tensor Q484.Stopping Filter Asymptotics Real

theorem fwScalePowerActual {κ : Type} [Fintype κ] [DecidableEq κ]
    {ι : Type*} {l : Filter ι} {m : ι → ℕ} {z H : ι → ℤ}
    (p : ∀ i, SmallNode κ (m i) (z i) (H i)) {D : ι → ℝ}
    (hD : ∀ᶠ i in l, 1 < D i)
    (hd : ∀ᶠ i in l, D i ≤ (((p i).S.map (p i).g.toAddMonoidHom ⊔ (p i).T).index : ℝ))
    (hB : (fun i => log ((p i).B : ℝ)) =o[l] (fun i => log (D i))) :
    ∀ᶠ i in l, (∀ e : ℕ, e ≤ 9 → ((p i).B : ℝ)^e ≤
      (((p i).S.map (p i).g.toAddMonoidHom ⊔ (p i).T).index : ℝ)) ∧
      Nonempty (EqualSideTest κ (m i) (z i) (H i)) := by
  filter_upwards [fwScaleNext p hD hd hB, hD, hd] with i hi hpos hidx
  obtain ⟨hb, _, _, _, _, htest⟩ := hi
  refine ⟨?_, htest⟩
  intro e he
  have hone : 1 ≤ ((p i).B : ℝ) := by exact_mod_cast (p i).pos
  have hp : 0 < D i := zero_lt_one.trans hpos
  calc
    _ ≤ ((p i).B : ℝ)^9 := pow_le_pow_right₀ hone he
    _ ≤ (D i ^ ((1 : ℝ) / 9))^9 := pow_le_pow_left₀ (zero_le_one.trans hone) hb _
    _ = D i := by
      rw [← Real.rpow_mul_natCast (le_of_lt hp)]
      norm_num
    _ ≤ _ := hidx

#print axioms fwScalePowerActual
end Q484.Unnumbered20

