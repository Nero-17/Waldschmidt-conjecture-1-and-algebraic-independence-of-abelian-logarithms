import JResumeAppActualLarge
namespace Q484.U27Actual
open Filter Asymptotics Q484.Tensor Q484.Stopping Q484.Unnumbered20

theorem smallBasis_relation_count {κ : Type} [Fintype κ] [DecidableEq κ]
    {ι : Type*} {l : Filter ι} {m : ι → ℕ} {z : ι → ℤ}
    (hm : Tendsto m l atTop) {δ : ℝ} (hδ : 0 < δ)
    (p : ∀ i, SmallNode κ (m i) (z i)
      ((2 : ℤ)^⌊(19/20 : ℝ) * (Real.log (m i) / Real.log 2)⌋₊ - 1))
    {D : ι → ℝ} (hD : ∀ᶠ i in l, 1 < D i)
    (hd : ∀ᶠ i in l, D i ≤ (((p i).S.map (p i).g.toAddMonoidHom ⊔ (p i).T).index : ℝ))
    (hB : (fun i => Real.log ((p i).B : ℝ)) =o[l] (fun i => Real.log (D i))) :
    ∀ᶠ i in l,
      let k := ⌊(19/20 : ℝ) * (Real.log (m i) / Real.log 2)⌋₊
      ∀ W : Finset ℤ, (∀ w ∈ W, ∃ e : ℕ, e ≤ 9 ∧ ∃ a b c d f : ℤ,
        |b| ≤ (((p i).B ^ e : ℕ) : ℤ) ∧ |d| ≤ (((p i).B ^ e : ℕ) : ℤ) ∧
        |f| ≤ (((p i).B ^ e : ℕ) : ℤ) ∧
        w * a = ((2 : ℤ)^k - 1 + 1 + w) * b ∧
        w * (((2 : ℤ)^k - 1) * c + d) = ((2 : ℤ)^k - 1 + 1 + w) * f ∧
        ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ f = 0)) →
        (W.card : ℝ) ≤ δ * (m i : ℝ) := by
  filter_upwards [smallBasis_fiveVanishing hm hδ p hD hd hB] with i hs
  intro k W hwitness
  let H := (2 : ℕ)^k - 1
  let B := ⌊(m i : ℝ) ^ (9/10 : ℝ)⌋₊
  obtain ⟨_, hcard, _, _, hvan⟩ := hs
  have hsub : W ⊆ exceptional H B := by
    intro w hw
    by_contra hout
    obtain ⟨e, he, a, b, c, d, f, hb, hd', hf, heq1, heq2, hnz⟩ := hwitness w hw
    exact hnz (hvan e he w a b c d f hout hb hd' hf heq1 heq2)
  exact le_trans (by exact_mod_cast Finset.card_le_card hsub :
    (W.card : ℝ) ≤ ((exceptional H B).card : ℝ)) hcard

end Q484.U27Actual
