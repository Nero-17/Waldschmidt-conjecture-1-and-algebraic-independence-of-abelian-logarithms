import Q484.MixedSlots.ThreeShiftGlobalModelN6
import Q484.MixedSlots.ThreeShiftRowsN6
namespace Q484.MixedSlots
open Q484.Mixed Q484.Local
open Q484.CompareFull Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F]
variable {k d m : ℕ} [NeZero (m^k)]
local notation "G" => Multiplicative (Fin d → ZMod (m^k))
local notation "Copies" => Fin ⌈(X m)^3⌉₊
local notation "R₀" => (Fin k × Copies)
local notation "A₀" => (JetIndex d (jetOrder m) × G)
local notation "I₀" => (JetIndex d (jetOrder m) × (Fin d → Fin (m^k)))

open Q484.ChartPhysical Q484.FourierCut

open Q484.OneEquation Q484.TraceComplex Q484.OnePlaceFull Q484.ExtensionsFull
open scoped NumberField

theorem threeShiftRowModelN6 {L : Type} [Field L] [NumberField L] [NumberField F]
    [Algebra L F] [IsScalarTower ℚ L F] [Nonempty Copies]
    (D : ℝ) (e₁ power c₀ : ℕ) (E C₀ u T A : ℝ)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k)))
    (g : (F ≃ₐ[L] F) → (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ)
    (direction : (Fin k → Fin d) → ℂ)
    (σ : F →ₐ[ℚ] ℂ) (imag : L) (himag : imag^2 = -1)
    (idx : Fin (k*(⌈X m^3⌉₊*d)) ≃ Fin k × Copies × Fin d)
    (M V : Fin k → Matrix (Fin d) (Fin d) ℂ) (hVM : ∀ t, V t * M t = 1)
    (base : (Fin k → Fin d) → L)
    (hdir : globalFullTransform M (fun i => σ ((algebraMap L F (base i)))) = direction)
    (ζ : F) (hζ : σ ζ = ZMod.stdAddChar (1 : ZMod (m^k))) (hroot : ζ ^ (m^k) = 1)
    (B b : ℝ) (hB : 1 ≤ B) (hB' : B ≤ (m:ℝ)^A) (hb : 1 ≤ b) (hb' : b ≤ (m:ℝ)^A)
    (hpow : B ≤ (m:ℝ)^power) (hM : ∀ t i j, ‖M t i j‖ ≤ B) (hV : ∀ t i j, ‖V t i j‖ ≤ B)
    (hdv : ∀ i, (c₀:F)*(algebraMap L F (base i)) ∈ (integralClosure ℤ F).toSubring)
    (hall : ∀ ψ : F →+* ℂ, ∀ i, ‖ψ ((algebraMap L F (base i)))‖ ≤ b) (hb₁ : b ≤ (m:ℝ)^power)
    (left : R₀ → BoundedFrequency d m → Matrix A₀ A₀ F)
    {H Δ : Type} [Fintype H] [DecidableEq H] [Fintype Δ] [DecidableEq Δ]
    {t : H → ℕ} (n c : ℕ)
    (split : A₀ ≃ Σ i, Fin (t i) × Δ)
    (rows : ∀ i, Matrix (Fin c) (Fin (t i)) F)
    (hscale : (smoothR m)^31 ≤ (n:ℝ))
    (hgroups : Fintype.card H * n ≤ 2 * ∑ i, t i)
    {Y : Type} [Fintype Y] [Nonempty Y] (q : ℕ) (hq : n ≤ q)
    (accept : R₀ × BoundedFrequency d m → (Fin d → ZMod (m^k)) → Prop)
    (shift : Y → (Fin d → ZMod (m^k)))
    (perm : R₀ × BoundedFrequency d m → Equiv.Perm (Fin d → ZMod (m^k)))
    (sparse : ∀ v y, (Finset.univ.filter fun a => ¬ accept v (y + shift a)).card*q ≤ Fintype.card Y)
    (corr : Matrix A₀ A₀ F)
    (hcorr : corr = sumGrid split (fun i => reindexedCorrection (Equiv.refl _) (rows i)))
    (hleft : ∀ (χ : G → G →* Fˣ), (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ∀ (r : R₀) (w : BoundedFrequency d m), ∃ L' E' : Matrix A₀ A₀ ℂ,
      (left r w).map σ.toRingHom = frequencyIdeal σ.toRingHom (fun _ => χ) divisionQ
        divisionQ_bijective (fun a => M a.1) (jetOrder m) r w + L' + E' ∧
      L'.rank ≤ Fintype.card (JetIndex d (jetOrder m)) *
        (Finset.univ.filter fun y => ¬ accept (r,w) (perm (r,w) y)).card ∧ ∀ i j, ‖E' i j‖ ≤ (2:ℝ)^(-((m:ℝ)*(smoothR m)^T)))
    (rawDen corrDen : Ideal (𝓞 F)) (hr : rawDen ≠ ⊥) (hcden : corrDen ≠ ⊥)
    (cost : normalizedLogNorm rawDen + normalizedLogNorm corrDen ≤ (m:ℝ)*(smoothR m)^u*Real.log 2)
    (rawClear : ∀ r w i j, IdealClears rawDen (left r w i j))
    (rowClear : ∀ i a b, IdealClears corrDen (rows i a b))
    (width : ℕ) (hw : ∀ i, t i ≤ width) (rawHeight rowHeight : ℝ) (hp : 0 ≤ rowHeight)
    (rawArch : ∀ r w (τ : F →+* ℂ) i j, ‖τ (left r w i j)‖ ≤ rawHeight)
    (rowArch : ∀ (τ : F →+* ℂ) i a b, ‖τ (rows i a b)‖ ≤ rowHeight)
    (hrpos : 0 ≤ rawHeight)
    (archCost : (Fintype.card A₀:ℝ)*(rawHeight*(1+(c:ℝ)*(((width:ℝ)+1)^c*rowHeight))) ≤ (2:ℝ)^((m:ℝ)*(smoothR m)^u))
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (m:ℝ)^e₁)
    (fw : Q484.Local.complexBallApproximation F)
    (ℓ a : ℕ) (hl : 0 < ℓ) (hs : 1 ≤ smoothR m)
    (hn : ℓ * ⌊smoothR m⌋₊ ^ 40 ≤ m^k)
    (hc : 2+2*(c:ℝ) ≤ smoothR m)
    :
    let R := ⌊smoothR m⌋₊
    let P := (m:ℝ)*D^(2*exponent d k)
    (3 * (ℓ * R ^ 40) : ℕ) ≤ P*(smoothR m)^C₀ →
    (∀ γ : F ≃ₐ[L] F, γ ≠ 1 →
      let τ := (orbitEmbedding σ γ).toRingHom
      ∀ r w,
      let basis := signedColumns (jetOrder m) (fun x : G => gridPoint (residuePoint ((g γ).val.mulVec x.toAdd)))
        (symbolDirections (M r.1)) (frequency (N := m^k) (fun i : JetIndex d (jetOrder m) => i.val))
      ∃ (inv : Matrix I₀ A₀ ℂ) (err : Matrix A₀ A₀ ℂ) (block Z : Matrix I₀ I₀ ℂ),
      inv * basis = 1 ∧
      inv * ((left r w).map τ - err) * basis = block + Z ∧
      (∀ x y, frequencyBox ℓ R x ≠ frequencyBox ℓ R y → block x y = 0) ∧
      Z.rank * R^31 ≤ a * Fintype.card A₀ ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ (2:ℝ)^(-(P*(smoothR m)^(2:ℝ))) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) block‖ ≤ 2^(P*(smoothR m)^C₀)) →
    ThreeModelAt L F k d m D e₁ power c₀ E ((2:ℝ)^30*a + 2^30*(2*c:ℕ)) C₀ u T A 1 S g direction := by
  intro R P hside boxes
  have bounds := threeShiftRowsN6 split rows corrDen rowClear hw rowHeight hp rowArch
  rw [← hcorr] at bounds
  exact threeShiftGlobalModelN6 D e₁ power c₀ E C₀ u T A S g direction σ imag himag
    idx M V hVM base hdir ζ hζ hroot B b hB hB' hb hb' hpow hM hV hdv hall hb₁ left
    n c split rows hscale hgroups q hq accept shift perm sparse corr hcorr hleft
    rawDen corrDen hr hcden cost rawClear bounds.1 rawHeight _ rawArch bounds.2 hrpos archCost
    hfield fw ℓ a hl hs hn hc hside boxes

#print axioms threeShiftRowModelN6
end Q484.MixedSlots
