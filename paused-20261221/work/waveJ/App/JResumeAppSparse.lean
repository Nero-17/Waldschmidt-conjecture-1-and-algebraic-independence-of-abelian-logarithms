import JU27FWActual
import JU27ExceptionalLimit

namespace Q484.U27Actual
open Filter Asymptotics Q484.Tensor Q484.Stopping Q484.Unnumbered20

theorem smallBasis_sparseSample {κ : Type} [Fintype κ] [DecidableEq κ]
    {ι : Type*} {l : Filter ι} {m : ι → ℕ} {z : ι → ℤ}
    (hm : Tendsto m l atTop) {δ : ℝ} (hδ : 0 < δ)
    (p : ∀ i, SmallNode κ (m i) (z i)
      ((2 : ℤ)^⌊(19/20 : ℝ) * (Real.log (m i) / Real.log 2)⌋₊ - 1))
    {D : ι → ℝ} (hD : ∀ᶠ i in l, 1 < D i)
    (hd : ∀ᶠ i in l, D i ≤ (((p i).S.map (p i).g.toAddMonoidHom ⊔ (p i).T).index : ℝ))
    (hB : (fun i => Real.log ((p i).B : ℝ)) =o[l] (fun i => Real.log (D i))) :
    ∀ᶠ i in l,
      let k := ⌊(19/20 : ℝ) * (Real.log (m i) / Real.log 2)⌋₊
      let H := (2 : ℕ)^k - 1
      let B := ⌊(m i : ℝ) ^ (9/10 : ℝ)⌋₊
      (H : ℤ) = (2 : ℤ)^k - 1 ∧
      ((exceptional H B).card : ℝ) ≤ δ * (m i : ℝ) ∧
      (∀ e : ℕ, e ≤ 9 → (p i).B ^ e ≤ B ∧ (p i).B ^ e ≤
        ((p i).S.map (p i).g.toAddMonoidHom ⊔ (p i).T).index) ∧
      (∀ w : ℤ, w ∉ exceptional H B → ∀ a : ℕ, a ∣ H + 1 →
        ∀ v : ℤ, w = (a : ℤ) * v → ∀ e : ℕ, e ≤ 9 →
          (((p i).B ^ e : ℕ) : ℤ) < |v|) ∧
      Nonempty (EqualSideTest κ (m i) (z i) ((2 : ℤ)^k - 1)) := by
  filter_upwards [smallBasis_integerSample p hD hd hB,
    hm.eventually (sample_budget_isLittleO.bound hδ)] with i hi hbound
  intro k H B
  obtain ⟨hcast, hcard, hpow, hout, htest⟩ := hi
  refine ⟨hcast, ?_, hpow, hout, htest⟩
  change ‖(((k + 1) * (2 * B + 1) : ℕ) : ℝ)‖ ≤ δ * ‖(m i : ℝ)‖ at hbound
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (Nat.cast_nonneg _)] at hbound
  exact (Nat.cast_le.mpr hcard).trans hbound

end Q484.U27Actual