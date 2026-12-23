import Q484.Compression.AssembleBox
import Q484.Compression.FullStationDefs
noncomputable section
namespace Q484.Compression
open Q484.Smooth Q484.Tensor Q484.Readout
open scoped Kronecker Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}

namespace BoxInputs
variable {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : BoxInputs Ξ X D κ W k m J d₀ N full q)

theorem recovery105_word {ι : Type} (letter : ι → Ξ) (w : List ι) :
    (w.map (fun j => u.data.1 (letter j))).prod =
      ((w.map letter).map u.U₀).prod := by
  rw [List.map_map]
  rfl

theorem recovery105_grid {ι : Type} (letter : ι → Ξ) {bound : ℝ} (hb : u.bound ≤ bound) :
    let Y' := (((JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))) × ((↥full → AddChar (faceBox (fun i => N * q i)) ℂ) × (↥full → D))) × (↥full → Fin (tileRows d₀ (∏ i, q i))))
    ∃ i : Matrix Y' X ℂ, ∃ p : Matrix X Y' ℂ, p * i = 1 ∧
      (∀ x y, ‖i x y‖ ≤ bound) ∧ (∀ x y, ‖p x y‖ ≤ bound) ∧
      ∀ w : List ι, (i * (w.map (fun j => u.data.1 (letter j))).prod * p -
        repeatedBlock (↥full → Fin (tileRows d₀ (∏ i, q i))) (Matrix.blockDiagonal
          (fun φ => (w.map fun l => u.M (letter l) φ).prod))).rank ≤
        (if w.isEmpty then Fintype.card Y' - Fintype.card X else 0) + (w.map (fun j => u.cost (letter j))).sum := by
  intro Y
  obtain ⟨i,p,hi,hiB,hpB,h⟩ := u.grid hb
  refine ⟨i,p,hi,hiB,hpB,?_⟩
  intro w
  have hw := h (w.map letter)
  simpa only [List.map_map, List.isEmpty_map, Function.comp_def, U₀] using hw

/- fullTranslation supplies the single-register cyclic shift. BoxInputs
has no field identifying its alphabet with the original station choices,
or deriving Δ and proper from one differential tensor. These identifications
remain necessary when constructing the actual letter map and u. -/
#print axioms recovery105_grid
end BoxInputs
end Q484.Compression
