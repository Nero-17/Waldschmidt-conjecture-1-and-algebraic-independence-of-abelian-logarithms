import Q484.Katz.Entry77MinorPack
import Q484.Compression.PhysicalCard
import Q484.Stopping.TargetTowerCardNat
namespace Q484.Katz
open Q484.Corners Q484.Upper Q484.Tensor Q484.Compression Q484.Smooth Q484.Readout Q484.Scales
open Q484.Criterion Q484.MovingCompare Q484.Stopping Real Filter
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1100

theorem entry77MinorPackActual {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {j d : ℕ} (hj : 2 ≤ j) (hd : 0 < d) {κ : Type} [Fintype κ] (e : (Fin j → Fin d) ≃ κ) :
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
    let G := Multiplicative (Fin d → ZMod N)
    ∀ [Nonempty β] [NeZero N] (S : AddSubgroup (κ → ZMod N)), S.index = M →
    (Fin k ≃ Fin j × β × Fin d) →
    let P₀ := allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin j → Fin d) → ZMod N))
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
    0 < Fintype.card X ∧ Fintype.card X ≤ 2^(A/2) ∧
    Fintype.card X = N^total * H ∧
    0 < H ∧ 0 < total ∧ 0 < total*s ∧ 40 ≤ (A:ℝ) ∧ ((total*s:ℕ):ℝ) ≤ A ∧ 0 < D ∧
    Packing (total*s) D A (Fintype.card (Fin a)) (Fintype.card (Fin r)) (Fintype.card Y) ρ ∧
    ⌊(Fintype.card (Fin a):ℝ)*Fintype.card (Fin r)*Fintype.card Y*((A:ℝ)^500)⁻¹⌋₊ ≤ ρ ∧
    D ≤ 2^A ∧ log D / log 2 ≤ (A:ℝ) ∧
    Fintype.card (Fin (Fintype.card (Fin a)) × (Fin r × Y)) + Fintype.card (Fin ρ) ≤ 2^(2*A^2) ∧
    Fintype.card Y ≤ 2^(2*A^2) ∧
    0 < r ∧ j*(3*2^j) ≤ A ∧ (r:ℝ) ≤ 2*exp T ∧
    exp T ≤ (deg i:ℝ)^(((1/2:ℝ)/4)*full.card) ∧ r*V₀^1000 ≤ N^total ∧ a*r*H ≤ 2^A ∧
    (((waveIndices x).card*(j*(3*2^j))*(8*A^500) : ℕ):ℝ) ≤ R^3 := by
  filter_upwards [entry77MinorPack scale hj hd, target_tower_card_nat scale hj d,
    scale.m_top.eventually (eventually_ge_atTop 1)] with i pack bound hm
  intro M R A N x J b β k J₀ G nb nz S hs idx P₀ P₁ W₀ W full X Y V₀ total s H D T r a ρ
  have hg : Fintype.card G = N^d := by
    simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card] using
      Fintype.card_congr (Multiplicative.toAdd : G ≃ (Fin d → ZMod N))
  have hx₀ : Fintype.card X ≤ 2^(A/2) := bound G hg.le P₀
  have hcard : Fintype.card X = N^total * H :=
    physical_card β W₀ e S hs idx (Equiv.refl G) J rfl
  have hx : 0 < Fintype.card X := by
    have hm' : 0 < M := hm
    have hr := smoothR_pos M
    have hJ : 0 < J₀ := Nat.mul_pos hm' (pow_pos (Nat.ceil_pos.mpr hr) _)
    have hL : 0 < J := Nat.ceil_pos.mpr (mul_pos (by exact_mod_cast hm') (pow_pos hr 40))
    let u : JetIndex d J₀ := ⟨fun _ => 0, by simpa [jetDegree] using hJ⟩
    let z : JetIndex (fullᶜ).card J := ⟨fun _ => 0, by simpa [jetDegree] using hL⟩
    exact Fintype.card_pos_iff.mpr ⟨(targetGridLabels e S β).symm (fun _ => 1, fun _ => 0),
      ((retainedBoxEquiv full M J).symm (fun _ => ⟨0,hm'⟩, z), fun _ => 1), fun _ => u⟩
  exact ⟨hx,hx₀,hcard,pack (G:=G) P₀ hx hx₀ hcard⟩

#print axioms entry77MinorPackActual
end Q484.Katz
