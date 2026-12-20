import Q484.SingleCrystal.StreamPrincipalPack
import Q484.SingleCrystal.DyadicStreamBoxModel
import Q484.Upper.BoxPhysicalCharge
namespace Q484.Katz
open Q484.Upper Q484.Tensor Q484.Compression Q484.Smooth Q484.Readout Q484.Scales
open Q484.Criterion Q484.MovingCompare Q484.Stopping Real Filter
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1100

theorem entry77MinorPack {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {j d : ℕ} (hj : 2 ≤ j) (hd : 0 < d) :
    ∀ᶠ i in atTop, 
    let M := seq i
    let R := smoothR M
    let A := auxU j M
    let N := M^j
    let x := gridY M
    let J := jetOrder M
    let b := d^j
    let β := Fin ⌈X M^3⌉₊
    let k := j*(⌈X M^3⌉₊*d)
    let J₀ := M*⌈R⌉₊^(j+65)
    ∀ {G : Type} [Nonempty β] 
    [Group G] [Fintype G] [DecidableEq G] [NeZero N]

    (P₀ : (↥(allSelections (Fin j) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    ,

    let P₁ := ↥((fullSelectionIndices (Fin j) (β × Fin d))ᶜ)
    let W₀ := (Fin j × β → JetIndex d J₀)
    let W := (P₁ → ZMod N) × W₀
    let full := collapsedFull P₁ (Fin j → β)
    let X := Subtype P₀ × ((RetainedBox full M J × (Fin j × β → G)) × W₀)
    let Y := JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))
    let V₀ := A*((waveIndices x).card+1)
    let total := b*full.card
    let s := gridS j M
    let H := Fintype.card Y
    let D := Fintype.card (sliceData H total N s)
    let T := log D + log H + 1 + 7*log 2 + 600*log A
    let r := ⌈exp T⌉₊
    let a := uniformActive (N^total) r V₀
    let ρ := ⌊(a:ℝ)*r*H*((A:ℝ)^500)⁻¹⌋₊
    0 < Fintype.card X → Fintype.card X ≤ 2^(A/2) →
    Fintype.card X = N^total * H →
    0 < H ∧ 0 < total ∧ 0 < total*s ∧ 40 ≤ (A:ℝ) ∧ ((total*s:ℕ):ℝ) ≤ A ∧ 0 < D ∧
    Packing (total*s) D A (Fintype.card (Fin a)) (Fintype.card (Fin r)) (Fintype.card Y) ρ ∧
    ⌊(Fintype.card (Fin a):ℝ)*Fintype.card (Fin r)*Fintype.card Y*((A:ℝ)^500)⁻¹⌋₊ ≤ ρ ∧
    D ≤ 2^A ∧ log D / log 2 ≤ (A:ℝ) ∧
    Fintype.card (Fin (Fintype.card (Fin a)) × (Fin r × Y)) + Fintype.card (Fin ρ) ≤ 2^(2*A^2) ∧
    Fintype.card Y ≤ 2^(2*A^2) ∧
    0 < r ∧ j*(3*2^j) ≤ A ∧ (r:ℝ) ≤ 2*exp T ∧
    exp T ≤ (deg i:ℝ)^(((1/2:ℝ)/4)*full.card) ∧ r*V₀^1000 ≤ N^total ∧ a*r*H ≤ 2^A ∧
    (((waveIndices x).card*(j*(3*2^j))*(8*A^500) : ℕ):ℝ) ≤ R^3 := by
  filter_upwards [streamPrincipalPack scale hj hd, dyadic_box_packing scale hj hd,
    boxPhysicalCharge scale (show 0 < j by omega)] with i pack dims charge
  intro M R A N x J b β k J₀ G nb _ _ _ nz P₀ _ _ P₁ W₀ W full X Y V₀ total s H D T r a ρ hx hx₀ hcard
  have hH : 0 < H := Nat.pos_of_ne_zero fun hh => by rw [hcard, hh, mul_zero] at hx; omega
  have hsize : N^total * H ≤ 2^(A/2) := hcard.symm.le.trans hx₀
  obtain ⟨hs,hu,hsU,hwidth,hpack,hρ,hw,hl,hrows⟩ := pack hH hsize
  obtain ⟨hr,hrT,hT,hvol,ha,_,_,_,_,_,hA⟩ := dims hH hsize
  have hY : Fintype.card Y ≤ 2^(2*A^2) := by
    have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne _)
    have h₁ : H ≤ N^total * H := Nat.le_mul_of_pos_left _ (by positivity)
    exact (h₁.trans hsize).trans (Nat.pow_le_pow_right (by decide)
      ((Nat.div_le_self A 2).trans ((Nat.le_self_pow (by decide : 2 ≠ 0) A).trans
      (Nat.le_mul_of_pos_left _ (by decide)))))
  exact ⟨hH, Nat.pos_of_mul_pos_right hs, hs, hu, hsU, hwidth, hpack, hρ, hw, hl, hrows, hY,
    hr, charge.1, hrT, hT, hvol, ha, charge.2⟩

#print axioms entry77MinorPack
end Q484.Katz
