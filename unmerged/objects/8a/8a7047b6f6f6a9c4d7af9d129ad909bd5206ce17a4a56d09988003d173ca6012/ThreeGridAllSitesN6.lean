import Q484.MixedSlots.ThreeGridReindexedBoxN6
import Q484.OneEquation.NodeGrid
namespace Q484.ChartPhysical
open Q484.Local Q484.Smooth Q484.Arch Q484.Mixed Q484.FourierCut Q484.Scales Q484.CompareFull
open scoped Classical Matrix
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {d k m sz ℓ a₀ : ℕ} [NeZero (m^k)] {β Vars K L Place : Type}
    [Field K] [Field L] [Algebra L K] [Algebra L ℂ]

local notation "J₀" => jetOrder m
local notation "G" => Multiplicative (Fin d → ZMod (m^k))
local notation "I" => JetIndex d (jetOrder m) × G

theorem threeGridAllSitesN6 (places : Finset Place)
    (perm : Place → Equiv.Perm I)
    (S : Place → (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ)
    (hperm : ∀ v ∈ places, ∀ i, (perm v i).1 = i.1 ∧ (perm v i).2.toAdd = (S v).val.mulVec i.2.toAdd)
    (raw : (Fin k × β) × BoundedFrequency d m → Matrix I I (MvPolynomial Vars K))
    (tangent : Matrix (Fin d) (Fin d) ℂ)
    (matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars L))
    (scale E₀ accuracy C₀ : ℝ) (ha : 2*d+2 ≤ a₀)
    (source : ∀ (i : Vars → Fin sz) (φ : K →ₐ[L] ℂ),
      let x := fun a => ((i a).val : ℤ)
      let M := fun _ : Fin k =>
        (tangent * matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun a => (x a : ℂ))))ᵀ
      let left : Fin k × β → BoundedFrequency d m → Matrix I I K := fun r w => (raw (r,w)).map (MvPolynomial.eval (fun a => (x a : K)))
      let I₀ := JetIndex d J₀ × (Fin d → Fin (m^k))
      ∃ g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ,
    (∀ (r : Fin k × β) (u : BoundedFrequency d m),
      let basis := signedColumns (jetOrder m) (fun x : G => gridPoint (residuePoint (g.val.mulVec x.toAdd)))
        (symbolDirections (M r.1)) (frequency (N := m^k) (fun i : JetIndex d (jetOrder m) => i.val))
      ∃ (inv : Matrix I₀ I ℂ) (err : Matrix I I ℂ) (B Z : Matrix I₀ I₀ ℂ),
      inv * basis = 1 ∧
      inv * ((left r u).map φ.toRingHom - err) * basis = B + Z ∧
      (∀ x y, frequencyBox ℓ ⌊smoothR m⌋₊ x ≠ frequencyBox ℓ ⌊smoothR m⌋₊ y → B x y = 0) ∧
      Z.rank * ⌊smoothR m⌋₊^31 ≤ (2*d+2) * Fintype.card I ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ (2:ℝ)^(-(scale*(smoothR m)^(max (E₀+3) accuracy + 4))) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ 2^(scale*(smoothR m)^C₀))) :
    ∀ v ∈ places, ∀ (i : Vars → Fin sz) (φ : K →ₐ[L] ℂ),
      let x := fun a => ((i a).val : ℤ)
      let M := fun _ : Fin k =>
        (tangent * matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun a => (x a : ℂ))))ᵀ
      let left : Fin k × β → BoundedFrequency d m → Matrix I I K := fun r w => (waveShear (perm v) (raw (r,w))).map (MvPolynomial.eval (fun a => (x a : K)))
      let I₀ := JetIndex d J₀ × (Fin d → Fin (m^k))
      ∃ g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ,
    (∀ (r : Fin k × β) (u : BoundedFrequency d m),
      let basis := signedColumns (jetOrder m) (fun x : G => gridPoint (residuePoint (g.val.mulVec x.toAdd)))
        (symbolDirections (M r.1)) (frequency (N := m^k) (fun i : JetIndex d (jetOrder m) => i.val))
      ∃ (inv : Matrix I₀ I ℂ) (err : Matrix I I ℂ) (B Z : Matrix I₀ I₀ ℂ),
      inv * basis = 1 ∧
      inv * ((left r u).map φ.toRingHom - err) * basis = B + Z ∧
      (∀ x y, frequencyBox ℓ ⌊smoothR m⌋₊ x ≠ frequencyBox ℓ ⌊smoothR m⌋₊ y → B x y = 0) ∧
      Z.rank * ⌊smoothR m⌋₊^31 ≤ a₀ * Fintype.card I ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ (2:ℝ)^(-(scale*(smoothR m)^(max (E₀+3) accuracy + 4))) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ 2^(scale*(smoothR m)^C₀)) := by
  intro v hv i φ x M left I₀
  obtain ⟨g,all⟩ := source i φ
  refine ⟨g * S v, ?_⟩
  intro r u
  dsimp only
  rw [threeGridCommonRawN6 (jetOrder m) (M r.1) g (S v) (perm v) (hperm v hv)]
  obtain ⟨inv,err,B,Z,hi,he,hbox,hr,herr,hB⟩ := all r u
  obtain ⟨hi',he',hn⟩ := threeGridReindexedBoxN6 (perm v) _ err inv _ B Z hi he
  exact ⟨inv.submatrix (Equiv.refl I₀) (perm v),waveShear (perm v) err,B,Z,hi',he',hbox,
    hr.trans (Nat.mul_le_mul_right _ ha),hn.trans herr,hB⟩
#print axioms threeGridAllSitesN6
end Q484.ChartPhysical
