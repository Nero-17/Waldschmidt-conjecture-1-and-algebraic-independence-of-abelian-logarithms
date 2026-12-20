import Q484.Stopping.JetBudget
import Q484.Stopping.JetRows
import Q484.Stopping.TargetGridKey

namespace Q484.CrystalFull
open Q484.Stopping Q484.Scales Q484.Smooth Q484.Compression Q484.MovingCompare Filter
open scoped Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

theorem joint_phase_dimensions {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) :
    ∀ᶠ i in atTop,
    let m := seq i
    let B := ⌈X m^3⌉₊
    let β := Fin B
    let N := m^k
    let r := k*(B*d)
    let n := d^k * B^k
    let J := m * ⌈smoothR m⌉₊^(k+65)
    let L := jetOrder m
    let P₂ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₂ (Fin k → β)
    let W₀ := Fin k × β → JetIndex d J
    let W := (P₂ → ZMod N) × (W₀ × (Fin (r-k) → Fin N))
    let Y := JetIndex (fullᶜ).card L × (((P₂ → ZMod N) × W₀) × (Fin r → Fin N))
    ∀ [NeZero N] {η G : Type} [Fintype η] [Fintype G],
    let H := Fintype.card Y
    ∀ (e : (Fin k → Fin d) ≃ η) (_g : G ≃ (Fin d → ZMod N)),
    ∃ (_idx : Fin r ≃ Fin k × β × Fin d) (coord : Fin n ≃ ↥full × η)
      (_row : ((P₂ → ZMod N) × (Fin k × β → JetIndex d J × G)) ×
        JetIndex (fullᶜ).card L ≃ Fin H)
      (_col : (Fin k → Fin N) × (W × JetIndex (fullᶜ).card L) ≃ Fin H),
    Function.Injective (targetGridEmbedding e coord) ∧
    Fintype.card η = d^k ∧ k * Fintype.card η ≤ jetConstant k d ∧
    full.card = B^k ∧ (fullᶜ).card ≤ (1+B)^k ∧
    Fintype.card W ≤ m^(jetConstant k d * (1+B)^k) ∧ 0 < H := by
  filter_upwards [jet_budget scale hk d hd,scale.m_top.eventually (eventually_ge_atTop 1)]
    with i jets hm
  intro m B β N r n J L P₂ full W₀ W Y nz η G _ _ H e g
  obtain ⟨hkr,hf,hr,hw⟩ := @jets nz
  have hpos : 0 < m := hm
  have hR := smoothR_pos m
  have hJ : 0 < J := Nat.mul_pos hpos (pow_pos (Nat.ceil_pos.mpr hR) _)
  have hL : 0 < L := Nat.ceil_pos.mpr (mul_pos (by exact_mod_cast hpos) (pow_pos hR 40))
  have hη : Fintype.card η = d^k := by
    rw [← Fintype.card_congr e,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  let idx : Fin r ≃ Fin k × β × Fin d := Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod,Fintype.card_fin,β,r])
  let coord : Fin n ≃ ↥full × η := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_prod,Fintype.card_coe,hη,hf,mul_comm (B^k)])
  obtain ⟨hH,⟨row⟩,⟨col⟩⟩ := jet_rows (N := N) (β := β) (G := G)
    idx hkr g P₂ (JetIndex (fullᶜ).card L) J hJ (orbit_jet_nonempty _ hL)
  refine ⟨idx,coord,row,col,(targetGridEmbedding e coord).injective,hη,?_,hf,hr,hw,hH⟩
  rw [hη]
  exact Nat.le_add_left _ _

end Q484.CrystalFull

