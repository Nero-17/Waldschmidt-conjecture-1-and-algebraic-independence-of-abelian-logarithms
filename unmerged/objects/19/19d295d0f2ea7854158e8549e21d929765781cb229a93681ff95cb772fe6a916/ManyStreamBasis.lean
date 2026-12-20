import Q484.JointCrystal.ManyPairBoxTargets
import Q484.Stopping.JetRows
import Q484.Stopping.JointGridInput
import Q484.Stopping.JetDimensions
namespace Q484.JointCrystal
open Q484.General Q484.Readout Q484.Smooth Q484.Scales Q484.Compression Q484.Stopping Q484.Tensor Filter
open Q484.Upper Q484.Height Q484.CrystalFull Q484.Corners Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true

theorem manyStreamBasis {σ : Type} [Fintype σ] [DecidableEq σ] {d r m : ℕ}
    (h : Fin d ≃ Letter σ) (u : Frame ℂ) (v : σ → Frame ℂ)
    (hd : 0 < d) (hm : 0 < m) [NeZero (m^(2*r))] [Nonempty (Fin ⌈X m^3⌉₊)]
    (S : AddSubgroup (Words σ r → ZMod (m^(2*r))))
    (hs : sampledBounds (pairColumn r u v) m (2*r) (m^(2*r)) S)
    {G : Type} [Fintype G] (eq : G ≃ (Fin d → ZMod (m^(2*r)))) :
    let k := 2*r
    let N := m^k
    let B := ⌈X m^3⌉₊
    let β := Fin B
    let J := jetOrder m
    let J₀ := m * ⌈smoothR m⌉₊^(k+65)
    let slots := k*(B*d)
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let n := d^k*full.card
    let W := (P₁ → ZMod N) × ((Fin k × β → JetIndex d J₀) × (Fin (slots-k) → Fin N))
    let Y := JetIndex (fullᶜ).card J × (((P₁ → ZMod N) × (Fin k × β → JetIndex d J₀)) × (Fin slots → Fin N))
    let H := Fintype.card Y
    let F := ↥full → Multiplicative (Words σ r → ZMod N)
    let M := fun _ : Fin k => manyBoxBasis h u v
    let dir := pureCoordinates k (manyDirection σ ℂ ∘ h)
    let enum := Equiv.arrowCongr (Equiv.refl (Fin k)) h
    let b := Real.exp (((k:ℝ)+6)*m*Real.log m) ^ Fintype.card ↥full
    ∃ (_slotsEq : Fin slots ≃ Fin k × β × Fin d)
      (coord : Fin n ≃ ↥full × Words σ r)
      (_row : ((P₁ → ZMod N) × (Fin k × β → JetIndex d J₀ × G)) × JetIndex (fullᶜ).card J ≃ Fin H)
      (_idx : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J)) ≃ Fin H)
      (f : (Fin n → Fin N) ↪ F)
      (A : Matrix (↥full → Fin m × Multiplicative S) F ℂ)
      (D : Matrix F (↥full → Fin m × Multiplicative S) ℂ),
      0 < H ∧ D * A = 1 ∧ A * D = 1 ∧
      (∀ y i, A y (f i) = ∏ t : ↥full, Complex.exp (2 * Real.pi * Complex.I *
        (∑ p, ((i p).val : ZMod N) * globalLabelValue S coord t (y t).2 p).val / N) *
        characterJet m (∑ p, ((i p).val : ℂ) * globalDirectionValue M dir enum coord t p) (y t).1) ∧
      (∀ y i, ‖A y i‖ ≤ b) ∧ (∀ i y, ‖D i y‖ ≤ b) := by
  intro k N B β J J₀ slots P₁ full n W Y H F M dir enum b
  have hB : 0 < B := (Classical.arbitrary (Fin B)).pos
  have hslots : k ≤ slots := Nat.le_mul_of_pos_right _ (Nat.mul_pos hB hd)
  let slotsEq : Fin slots ≃ Fin k × β × Fin d :=
    (Fintype.equivFinOfCardEq (by simp [slots,β])).symm
  let coord : Fin n ≃ ↥full × Words σ r := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_prod,← Fintype.card_congr enum,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_fin,Fintype.card_coe,mul_comm])).symm
  have hR := smoothR_pos m
  have hJ : 0 < J₀ := Nat.mul_pos hm (pow_pos (Nat.ceil_pos.mpr hR) _)
  have hL : 0 < J := Nat.ceil_pos.mpr (mul_pos (by exact_mod_cast hm) (pow_pos hR 40))
  obtain ⟨hH,⟨row⟩,⟨idx⟩⟩ := jet_rows (N := N) (β := β) (G := G)
    slotsEq hslots eq P₁ (JetIndex (fullᶜ).card J) J₀ hJ (orbit_jet_nonempty _ hL)
  obtain ⟨D,hda,had,ha,hd',hA⟩ := joint_grid_input S (pairColumn r u v) hs coord.toEmbedding
  refine ⟨slotsEq,coord,row,idx,jointFrequency coord.toEmbedding,
    jointMatrix (fun _ : ↥full => sampleForward (latticePair S) (latticeNode (pairColumn r u v)) m),
    D,hH,hda,had,?_,ha,hd'⟩
  unfold M dir enum
  rw [manyPairWindowDirection h u v coord]
  exact hA
#print axioms manyStreamBasis
end Q484.JointCrystal

