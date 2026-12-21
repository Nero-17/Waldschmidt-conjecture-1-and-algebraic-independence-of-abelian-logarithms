import JN3PickH
import JN3GridMono

namespace Q484.N3Flux

/-- The same sample and space are used for all registers and precisions. -/
theorem samplePrecisionJoin {ι : Type*} (box : Finset ι) (bound : ι → ℕ)
    {Node : ℕ → Type*} {Space Sample : (n : ℕ) → Node n → Type*}
    (samples : ∀ n j, Sample n j) (W : ∀ n j, Space n j)
    (precision : ℕ → ∀ n j, Sample n j → Space n j → Prop)
    (register : ι → ∀ n j, Sample n j → Space n j → Prop)
    (threshold : ι → ℕ)
    (hp : ∀ H : ℕ, 0 < H → ∃ N : ℕ, ∀ n ≥ N, ∀ j,
      precision H n j (samples n j) (W n j))
    (hr : ∀ i ∈ box, ∀ n ≥ threshold i, ∀ j,
      register i n j (samples n j) (W n j)) :
    ∃ H : ℕ, 0 < H ∧ (∀ i ∈ box, bound i < H) ∧
      ∃ N : ℕ, ∀ n ≥ N, ∀ j, precision H n j (samples n j) (W n j) ∧
        ∀ i ∈ box, register i n j (samples n j) (W n j) := by
  obtain ⟨H, hpos, hb, N, hN⟩ := pickH_apply box bound W
    (fun H n j => precision H n j (samples n j)) hp
  refine ⟨H, hpos, hb, max N (box.sup threshold), ?_⟩
  intro n hn j
  obtain ⟨hl, hall⟩ := gridCommonBoxMono box W
    (fun i m k => register i m k (samples m k)) threshold hr N n hn
  exact ⟨hN n hl j, hall j⟩

end Q484.N3Flux
