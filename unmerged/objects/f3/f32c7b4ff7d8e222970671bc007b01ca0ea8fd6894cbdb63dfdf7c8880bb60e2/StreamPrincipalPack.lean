import Q484.SingleCrystal.DyadicPacking
import Q484.SingleCrystal.DyadicWidth
namespace Q484.Criterion
open Q484.Tensor Q484.Smooth Q484.Scales Q484.Stopping Q484.Compression
open Q484.MovingCompare Q484.Upper Real Filter
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option synthInstance.maxSize 8192
set_option exponentiation.threshold 1100


theorem streamPrincipalPack {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) :
    ∀ᶠ j in atTop,
    let m := seq j
    let B := ⌈(X m)^3⌉₊
    let N := m^k
    let U := auxU k m
    let V := U*((waveIndices (gridY m)).card+1)
    let s := gridS k m
    let J₀ := m * ⌈smoothR m⌉₊^(k+65)
    let P := ↥((fullSelectionIndices (Fin k) (Fin B × Fin d))ᶜ)
    let full := collapsedFull P (Fin k → Fin B)
    let total := d^k*full.card
    let slots := k*(B*d)
    ∀ [NeZero N] [Nonempty (Fin B)],
    let W₀ := (Fin k × Fin B → JetIndex d J₀)
    let Y := JetIndex (fullᶜ).card (jetOrder m) × (((P → ZMod N) × W₀) × (Fin slots → Fin N))
    let H := Fintype.card Y
    let D := Fintype.card (sliceData H total N s)
    let T := log D + log H + 1 + 7*log 2 + 600*log U
    let r := ⌈exp T⌉₊
    let a := uniformActive (N^total) r V
    0 < H → N^total * H ≤ 2^(U/2) →
    let ρ := ⌊(a:ℝ)*r*H*((U:ℝ)^500)⁻¹⌋₊
    0 < total*s ∧ 40 ≤ (U:ℝ) ∧ ((total*s:ℕ):ℝ) ≤ U ∧ 0 < D ∧
    Packing (total*s) D U (Fintype.card (Fin a)) (Fintype.card (Fin r)) (Fintype.card Y) ρ ∧
    ⌊(Fintype.card (Fin a):ℝ)*Fintype.card (Fin r)*Fintype.card Y*((U:ℝ)^500)⁻¹⌋₊ ≤ ρ ∧
    D ≤ 2^U ∧ log D / log 2 ≤ (U:ℝ) ∧
    Fintype.card (Fin (Fintype.card (Fin a)) × (Fin r × Y)) + Fintype.card (Fin ρ) ≤ 2^(2*U^2) := by
  filter_upwards [dyadic_box_packing scale hk hd] with j box
  intro m B N U V s J₀ P full total slots nz nb W₀ Y H D T r a hH hx ρ
  obtain ⟨_,_,_,_,ha,hs,hu,hsU,hD,pack,hU⟩ := box hH hx
  obtain ⟨h1,h2,h3⟩ := dyadic_width (s:=s) hx hU ha hD
  simp only [Fintype.card_fin, Fintype.card_prod]
  exact ⟨hs,hu,hsU,hD,pack,le_rfl,h1,h2,h3⟩

#print axioms streamPrincipalPack
end Q484.Criterion
