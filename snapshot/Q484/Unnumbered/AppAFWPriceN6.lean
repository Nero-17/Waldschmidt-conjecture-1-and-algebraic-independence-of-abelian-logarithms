import Q484.Unnumbered.AppAPriceN6

namespace Q484.Tensor
open Q484.Stopping Filter

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem FWSideTest.scale_le_level {m : ℕ} {z H : ℤ} (p : FWSideTest κ m z H) :
    p.scale ≤ (m : ℝ) := by
  letI : NeZero p.N := p.hn
  have hd : (p.S.map p.g.toAddMonoidHom ⊔ p.T).index ∣
      (p.S.map p.g.toAddMonoidHom).index := AddSubgroup.index_dvd_of_le le_sup_left
  have he : (p.S.map p.g.toAddMonoidHom).index = p.S.index := p.S.index_map_equiv p.g
  rw [he] at hd
  have hs : 0 < p.S.index := Nat.pos_of_ne_zero p.S.index_ne_zero_of_finite
  exact p.index.trans (Nat.cast_le.mpr ((Nat.le_of_dvd hs hd).trans_eq p.hm))

theorem FWSideTest.power_price {m : ℕ} {z H : ℤ} (p : FWSideTest κ m z H)
    {δ : ℝ} (hδ : 0 ≤ δ) (hb : (p.B : ℝ) ≤ p.scale ^ (δ / 9)) :
    (p.B : ℝ)^(p.n+1) ≤ p.scale ^ δ := by
  obtain ⟨u,_⟩ := integralForm_column_basis p.a p.lin
  have hd := Fintype.card_le_of_injective (fun i => p.e (u i)) (p.e.injective.comp u.injective)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hd
  have hp := zero_le_one.trans p.large.le
  calc
    _ ≤ (p.scale ^ (δ / 9))^(p.n+1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hb _
    _ ≤ (p.scale ^ (δ / 9))^9 :=
      pow_le_pow_right₀ (Real.one_le_rpow p.large.le (by positivity)) (by omega)
    _ = _ := by
      rw [← Real.rpow_mul_natCast hp]
      congr 1
      push_cast
      ring

/-- Either subpower scales or the full uniform small-basis estimate suffice.
The tests, dimensions and relabellings may vary with the index. -/
theorem appAFWPriceN6 {ι : Type} {l : Filter ι} {m : ι → ℕ} {z H : ι → ℤ}
    (p : ∀ i, FWSideTest κ (m i) (z i) (H i))
    (h : (∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, (p i).scale ≤ (m i : ℝ)^δ) ∨
      (∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, ((p i).B : ℝ) ≤ (p i).scale ^ δ)) :
    (∀ i, ((p i).B : ℝ)^((p i).n+1) ≤ (p i).scale) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ((p i).B : ℝ)^((p i).n+1) ≤ (m i : ℝ)^ε := by
  have base (i : ι) : ((p i).B : ℝ)^((p i).n+1) ≤ (p i).scale := by
    simpa only [Real.rpow_one] using (p i).power_price (δ := 1) zero_le_one (p i).small
  refine ⟨base,?_⟩
  intro ε he
  rcases h with h | h
  · filter_upwards [h ε he] with i hi
    exact (base i).trans hi
  · filter_upwards [h (ε/9) (by positivity)] with i hi
    exact ((p i).power_price he.le hi).trans
      (Real.rpow_le_rpow (zero_le_one.trans (p i).large.le) (p i).scale_le_level he.le)

#print axioms appAFWPriceN6
end Q484.Tensor
