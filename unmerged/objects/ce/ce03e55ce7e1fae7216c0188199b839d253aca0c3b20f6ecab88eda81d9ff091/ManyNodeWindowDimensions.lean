import Q484.Stopping.JetDimensions
import Q484.Scales.CoordinateGrid
import Q484.Smooth.SliceDimension
namespace Q484.JointCrystal
open Q484.MovingCompare Q484.Corners Q484.Upper Q484.Smooth Q484.Scales Q484.Compression Q484.Stopping Filter
open scoped Classical Fin.CommRing
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

private theorem manyNodeDimCard {X σ Γ : Type} [Fintype X] [Fintype Γ]
    (full : Finset σ) {H m N a b : ℕ} (e : X ≃ Fin H × (↥full → Fin m × Γ))
    (hs : m * Fintype.card Γ = N^a) (hf : full.card = b) :
    Fintype.card X = H*N^(a*b) := by
  rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,
    Fintype.card_prod,Fintype.card_fin,hs,Fintype.card_coe,hf,pow_mul]

theorem manyNodeWindowDimensions {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) :
    ∀ᶠ i in atTop,
    let m := seq i
    let β := Fin ⌈X m^3⌉₊
    let N := m^k
    let J := jetOrder m
    let J₀ := m*⌈smoothR m⌉₊^(k+65)
    let k₃ := k*(⌈X m^3⌉₊*d)
    let m₁ := d^k*⌈X m^3⌉₊^k
    let s := gridS k m
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let G := Multiplicative (Fin d → ZMod N)
    let W₀ := (P₁ → ZMod N) × (Fin k × β → JetIndex d J₀)
    let W₂ := (P₁ → ZMod N) × ((Fin k × β → JetIndex d J₀) × (Fin (k₃-k) → Fin N))
    ∀ [NeZero N] {κ : Type} [Fintype κ] [DecidableEq κ]
      (e : (Fin k → Fin d) ≃ κ) (idx : Fin k₃ ≃ Fin k × β × Fin d)
      (S : AddSubgroup (κ → ZMod N)) [Fintype S], S.index = m →
    let P₀ := allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N))
    let X₀ := Subtype P₀ × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))
    ∃ (H : ℕ)
      (_row : ((P₁ → ZMod N) × (Fin k × β → JetIndex d J₀ × G)) × JetIndex (fullᶜ).card J ≃ Fin H)
      (_col : (Fin k → Fin N) × (W₂ × JetIndex (fullᶜ).card J) ≃ Fin H)
      (_idx₀ : (Fin k₃ → Fin N) × (W₀ × JetIndex (fullᶜ).card J) ≃ Fin H),
      0 < H ∧ H*N^m₁ ≤ 2^(auxU k m/2) ∧ Fintype.card X₀ = H*N^m₁ ∧ 0 < m₁*s ∧
      ∃ b₀ : ℕ, Nonempty (sliceData H m₁ N s) ∧ 0 < b₀ ∧ Nonempty (Fin b₀ ≃ sliceData H m₁ N s) := by
  have hk' : 0 < k := by omega
  filter_upwards [jet_budget scale hk d hd, target_tower_card_nat scale hk d,
    scale.coordinate_grid hk' (pow_pos hd k),scale.grid_dyadic hk',
    scale.m_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with i jets size grid dy hm hr
  intro m β N J J₀ k₃ m₁ s P₁ full G W₀ W₂ nz κ _ _ e idx S _ hi P₀ X₀
  obtain ⟨hkr,hf,_⟩ := @jets nz
  have hpos : 0 < m := hm
  have hR := smoothR_pos m
  have hJ : 0 < J₀ := Nat.mul_pos hpos (pow_pos (Nat.ceil_pos.mpr hR) _)
  have hL : 0 < J := Nat.ceil_pos.mpr (mul_pos (by exact_mod_cast hpos) (pow_pos hR 40))
  let eq : G ≃ (Fin d → ZMod N) := Multiplicative.toAdd
  obtain ⟨H,hH,⟨row⟩,⟨col⟩,⟨idx₀⟩⟩ := orbit_register_card (N := N) (β := β) (G := G)
    idx hkr eq P₁ (JetIndex (fullᶜ).card J) J₀ hJ (orbit_jet_nonempty _ hL)
  have hg : Fintype.card G = N^d := by
    simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using Fintype.card_congr eq
  have bound : Fintype.card X₀ ≤ 2^(auxU k m/2) := size G hg.le P₀
  have hκ : Fintype.card κ = d^k := by
    simpa only [Fintype.card_fun,Fintype.card_fin] using (Fintype.card_congr e).symm
  have hs : m * Fintype.card (Multiplicative S) = N^(d^k) := by
    rw [← index_card_multiplicative S m hi,
      Fintype.card_congr (Multiplicative.toAdd : Multiplicative (κ → ZMod N) ≃ (κ → ZMod N)),
      Fintype.card_fun,ZMod.card,hκ]
  let rows := multiJointRows (RetainedBox full m J) (Fin k × β) G d J₀
  let orb := orbitEquiv full m J (Multiplicative S)
  let E₀ := ((Equiv.refl (Subtype P₀)).prodCongr rows).trans
    (globalPassiveRow (targetGridLabels e S β) orb row)
  have hx : Fintype.card X₀ = H*N^m₁ := by
    have hf' : full.card = ⌈X m^3⌉₊^k := hf
    exact manyNodeDimCard full E₀ hs hf'
  have hq : 0 < N/2^s := by
    apply Nat.div_pos _ (by positivity)
    have r : 1 ≤ smoothR m := hr
    have u : (2:ℝ)^s ≤ (m:ℝ)^k :=
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ r (n:=20))).trans dy.2
    exact_mod_cast u
  have hp : 0 < Fintype.card (sliceData H m₁ N s) := by
    simp only [sliceData,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    exact Nat.mul_pos hH (pow_pos hq _)
  exact ⟨H,row,col,idx₀,hH,hx ▸ bound,hx,grid.2.2.2.2.2.2.1,
    _,Fintype.card_pos_iff.mp hp,hp,⟨(Fintype.equivFin _).symm⟩⟩
#print axioms manyNodeWindowDimensions
end Q484.JointCrystal

