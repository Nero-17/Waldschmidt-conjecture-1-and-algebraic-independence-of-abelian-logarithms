import Q484.MixedSlots.ThreeShiftFixedModelN6
import Q484.MixedSlots.ThreeShiftFixedBoundsN6
import Q484.MixedSlots.ThreeShiftTensorN6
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

variable {k d m : ℕ}






open Q484.ChartPhysical Q484.FourierCut

open Q484.OneEquation Q484.TraceComplex Q484.OnePlaceFull Q484.ExtensionsFull
open scoped NumberField

theorem threeShiftTowerN6 {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    (base : (Fin k → Fin d) → L) (Y₀ : Matrix (Fin d) (Fin d) ℂ) :
    ∃ c₀ : ℕ, 0 < c₀ ∧ ∃ b : ℝ, 1 ≤ b ∧
    ∀ {m : ℕ} [NeZero (m^k)] {F : Type} [Field F] [NumberField F]
    [Algebra L F] [IsScalarTower ℚ L F] [Nonempty (Fin ⌈(X m)^3⌉₊)]
    (D : ℝ) (e₁ power : ℕ) (E C₀ u T A : ℝ)
    (g : (F ≃ₐ[L] F) → (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ)
    (σ : F →ₐ[ℚ] ℂ) (hσ : ∀ z, σ (algebraMap L F z) = algebraMap L ℂ z)
    (imag : L) (himag : imag^2 = -1)
    (V : Matrix (Fin d) (Fin d) ℂ) (hVM : V * Y₀.transpose = 1)
    (ζ : F) (hζ : σ ζ = ZMod.stdAddChar (1 : ZMod (m^k))) (hroot : ζ ^ (m^k) = 1)
    (B : ℝ) (hB : 1 ≤ B) (hB' : B ≤ (m:ℝ)^A) (hb' : b ≤ (m:ℝ)^A)
    (hpow : B ≤ (m:ℝ)^power) (hM : ∀ i j, ‖Y₀.transpose i j‖ ≤ B) (hV : ∀ i j, ‖V i j‖ ≤ B)
    (hb₁ : b ≤ (m:ℝ)^power)
    (left : ((Fin k × (Fin ⌈(X m)^3⌉₊))) → BoundedFrequency d m → Matrix ((JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k))))) ((JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k))))) F)
    {H Δ : Type} [Fintype H] [DecidableEq H] [Fintype Δ] [DecidableEq Δ]
    {t : H → ℕ} (n c : ℕ)
    (split : ((JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k))))) ≃ Σ i, Fin (t i) × Δ)
    (rows : ∀ i, Matrix (Fin c) (Fin (t i)) F)
    (hscale : (smoothR m)^31 ≤ (n:ℝ))
    (hgroups : Fintype.card H * n ≤ 2 * ∑ i, t i)
    {Y : Type} [Fintype Y] [Nonempty Y] (q : ℕ) (hq : n ≤ q)
    (accept : ((Fin k × (Fin ⌈(X m)^3⌉₊))) × BoundedFrequency d m → (Fin d → ZMod (m^k)) → Prop)
    (shift : Y → (Fin d → ZMod (m^k)))
    (perm : ((Fin k × (Fin ⌈(X m)^3⌉₊))) × BoundedFrequency d m → Equiv.Perm (Fin d → ZMod (m^k)))
    (sparse : ∀ v y, (Finset.univ.filter fun a => ¬ accept v (y + shift a)).card*q ≤ Fintype.card Y)
    (corr : Matrix ((JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k))))) ((JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k))))) F)
    (hcorr : corr = sumGrid split (fun i => reindexedCorrection (Equiv.refl _) (rows i)))
    (hleft : ∀ (χ : (Multiplicative (Fin d → ZMod (m^k))) → (Multiplicative (Fin d → ZMod (m^k))) →* Fˣ), (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ∀ (r : ((Fin k × (Fin ⌈(X m)^3⌉₊)))) (w : BoundedFrequency d m), ∃ L' E' : Matrix ((JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k))))) ((JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k))))) ℂ,
      (left r w).map σ.toRingHom = frequencyIdeal σ.toRingHom (fun _ => χ) divisionQ
        divisionQ_bijective (fun _ => Y₀.transpose) (jetOrder m) r w + L' + E' ∧
      L'.rank ≤ Fintype.card (JetIndex d (jetOrder m)) *
        (Finset.univ.filter fun y => ¬ accept (r,w) (perm (r,w) y)).card ∧ ∀ i j, ‖E' i j‖ ≤ (2:ℝ)^(-((m:ℝ)*(smoothR m)^T)))
    (den : Ideal (𝓞 F)) (hne : den ≠ ⊥)
    (hlog : normalizedLogNorm den ≤ (m:ℝ)*(smoothR m)^u*Real.log 2)
    (hden : ∀ r w i j, IdealClears den ((left r w * corr) i j))
    (hsize : ∀ r w (τ : F →+* ℂ) i j, ‖τ ((left r w * corr) i j)‖ ≤ (2:ℝ)^((m:ℝ)*(smoothR m)^u))
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (m:ℝ)^e₁)
    (fw : Q484.Local.complexBallApproximation F)
    (ℓ a : ℕ) (hl : 0 < ℓ) (hs : 1 ≤ smoothR m)
    (hn : ℓ * ⌊smoothR m⌋₊ ^ 40 ≤ m^k)
    (hc : 2+2*(c:ℝ) ≤ smoothR m),
    let R := ⌊smoothR m⌋₊
    let P := (m:ℝ)*D^(2*exponent d k)
    (3 * (ℓ * R ^ 40) : ℕ) ≤ P*(smoothR m)^C₀ →
    (∀ γ : F ≃ₐ[L] F, γ ≠ 1 →
      let τ := (orbitEmbedding σ γ).toRingHom
      ∀ r w,
      let basis := signedColumns (jetOrder m) (fun x : (Multiplicative (Fin d → ZMod (m^k))) => gridPoint (residuePoint ((g γ).val.mulVec x.toAdd)))
        (symbolDirections Y₀.transpose) (frequency (N := m^k) (fun i : JetIndex d (jetOrder m) => i.val))
      ∃ (inv : Matrix ((JetIndex d (jetOrder m) × (Fin d → Fin (m^k)))) ((JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k))))) ℂ) (err : Matrix ((JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k))))) ((JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k))))) ℂ) (block Z : Matrix ((JetIndex d (jetOrder m) × (Fin d → Fin (m^k)))) ((JetIndex d (jetOrder m) × (Fin d → Fin (m^k)))) ℂ),
      inv * basis = 1 ∧
      inv * ((left r w).map τ - err) * basis = block + Z ∧
      (∀ x y, frequencyBox ℓ R x ≠ frequencyBox ℓ R y → block x y = 0) ∧
      Z.rank * R^31 ≤ a * Fintype.card ((JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k))))) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ (2:ℝ)^(-(P*(smoothR m)^(2:ℝ))) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) block‖ ≤ 2^(P*(smoothR m)^C₀)) →
    ThreeModelAt L F k d m D e₁ power c₀ E ((2:ℝ)^30*a + 2^30*(2*c:ℕ)) C₀ u T A 1 ⊥ g ((Q484.Tensor.tensorMatrix k Y₀).mulVec (algebraMap L ℂ ∘ base)) := by
  intro R P hside boxes
  obtain ⟨c₀,hc₀,b,hb,all⟩ := threeShiftFixedBoundsN6 base
  refine ⟨c₀,hc₀,b,hb,?_⟩
  intro m _ F _ _ _ _ _ D e₁ power E C₀ u T A g σ hσ imag himag V hVM ζ hζ hroot
    B hB hB' hb' hpow hM hV hb₁ left H Δ _ _ _ _ t n c split rows hscale hgroups Y _ _
    q hq accept shift perm sparse corr hcorr hleft den hne hlog hden hsize hfield fw ℓ a hl hs hn hc
  let idx : Fin (k*(⌈X m^3⌉₊*d)) ≃ Fin k × (Fin ⌈(X m)^3⌉₊) × Fin d :=
    Fintype.equivOfCardEq (by simp)
  exact threeShiftFixedModelN6 D e₁ power c₀ E C₀ u T A ⊥ g _ σ imag himag idx
    (fun _ => Y₀.transpose) (fun _ => V) (fun _ => hVM) base
    (threeShiftTensorN6 σ hσ Y₀ base).1 ζ hζ hroot B b hB hB' hb hb' hpow
    (fun _ => hM) (fun _ => hV) (all F).1 (all F).2 hb₁ left n c split rows hscale hgroups
    q hq accept shift perm sparse corr hcorr hleft den hne hlog hden hsize hfield fw ℓ a hl hs hn hc

#print axioms threeShiftTowerN6
end Q484.MixedSlots
