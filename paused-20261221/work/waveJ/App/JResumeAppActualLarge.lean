import JResumeAppSparse
import JU27LargeActual
import JU27Growth

namespace Q484.U27Actual
open Filter Asymptotics Q484.Tensor Q484.Stopping Q484.Unnumbered20

theorem smallBasis_fiveVanishing {κ : Type} [Fintype κ] [DecidableEq κ]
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
      Nonempty (EqualSideTest κ (m i) (z i) ((2 : ℤ)^k - 1)) ∧
      ∀ e : ℕ, e ≤ 9 → ∀ w u₁ u₂ u₃ u₄ u₅ : ℤ, w ∉ exceptional H B →
        |u₂| ≤ (((p i).B ^ e : ℕ) : ℤ) →
        |u₄| ≤ (((p i).B ^ e : ℕ) : ℤ) →
        |u₅| ≤ (((p i).B ^ e : ℕ) : ℤ) →
        w * u₁ = ((2 : ℤ)^k - 1 + 1 + w) * u₂ →
        w * (((2 : ℤ)^k - 1) * u₃ + u₄) = ((2 : ℤ)^k - 1 + 1 + w) * u₅ →
        u₁ = 0 ∧ u₂ = 0 ∧ u₃ = 0 ∧ u₄ = 0 ∧ u₅ = 0 := by
  filter_upwards [smallBasis_sparseSample hm hδ p hD hd hB,
    hm.eventually sample_height_eventually] with i hs hlarge
  intro k H B
  obtain ⟨hcast, hcard, hpow, _, htest⟩ := hs
  refine ⟨hcast, hcard, hpow, htest, ?_⟩
  intro e he9 w u₁ u₂ u₃ u₄ u₅ hz h₂ h₄ h₅ he hf
  have hb : (((p i).B ^ e : ℕ) : ℤ) ≤ B := Int.ofNat_le.mpr (hpow e he9).1
  obtain ⟨h2,h5,h1,_,hlast⟩ := (sample_two_relations (m i)).2 w u₁ u₂ u₃ u₄ u₅ hz
    (h₂.trans hb) (h₄.trans hb) (h₅.trans hb) he hf
  obtain ⟨h3,h4⟩ := hlast hlarge
  exact ⟨h1,h2,h3,h4,h5⟩

end Q484.U27Actual