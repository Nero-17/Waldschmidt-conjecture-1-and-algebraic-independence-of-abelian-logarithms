import Q484.QuantFull.SourceRetainedBudget
import Q484.MixedFull.MixedGridWave
namespace Q484.QuantTheta
open Filter Q484.Scales Q484.Smooth Q484.Readout Q484.Main Q484.Mixed
open scoped Classical
set_option maxHeartbeats 2400000
theorem receivingRetainedBudget {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {U : Type} [Fintype U] [DecidableEq U] {d : ℕ} (ιe : Fin d ≃ Letter U) {power : ℕ} (hp : 2 ≤ power)
    (k d₀ b : ℕ) {α T C : ℝ} (hα : 0 ≤ α) (hT : 0 ≤ T)
    (hC : ((d₀+7+2+8:ℕ):ℝ) ≤ C) :
    ∀ᶠ j in atTop,
      let m := seq j
      let N := m^power
      let R := smoothR m
      let P := precision α m (deg j)
      let H := ⌈P * R ^ ((d₀+7+2+6:ℕ):ℝ)⌉₊
      let s := ((d₀+7+2+6:ℕ):ℝ) + 1
      let bits := ⌈P * R ^ (s + T + (k:ℝ) + 70)⌉₊
      let ℓ := ⌈P * R ^ (s + T + (k:ℝ) + 70 + ((b:ℝ)+1) + 1)⌉₊
      0 < ℓ ∧ 0 < ⌊R⌋₊ ∧ ℓ * ⌊R⌋₊ ^ 40 ≤ N ∧ ℓ ≤ m^2 ∧
      ∀ [NeZero N], ∀ J ≤ m * ⌈R⌉₊^(k+65),
      (Fintype.card (JetIndex d J × Multiplicative (Fin d → ZMod N)) : ℝ) *
        (1/2:ℝ)^bits ≤ (2:ℝ)^(-(P*R^T)) ∧
      (2*(m:ℝ)^2 + 1)^d * 2^H ≤ (2:ℝ)^(P*R^C) := by
  filter_upwards [sourceRetainedBudget scale U d hp k (d₀+7) b hα hT hC] with j h
  intro m N R P H s bits ℓ
  obtain ⟨hl,hf,hn,hm,hb⟩ := h
  refine ⟨hl,hf,hn,hm,?_⟩
  intro nz J hJ
  have he : Multiplicative (Fin d → ZMod N) ≃ Multiplicative (FullGrid U N) :=
    (mixedOrder ιe N).trans Multiplicative.toAdd.symm
  rw [Fintype.card_congr (Equiv.prodCongr (Equiv.refl (JetIndex d J)) he)]
  exact @hb nz J hJ

#print axioms receivingRetainedBudget
end Q484.QuantTheta
