import Q484.MixedSlots.ThreeShiftDivision
namespace Q484.MixedSlots
open Q484.Mixed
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

theorem threeShiftCorrectionN6 {L : Type} [Field L] [NumberField L] [NumberField F]
    [Algebra L F] [IsScalarTower ℚ L F] [Nonempty Copies]
    (D : ℝ) (e₁ power c₀ : ℕ) (E C₀ u T A : ℝ)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k)))
    (g : (F ≃ₐ[L] F) → (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ)
    (direction : (Fin k → Fin d) → ℂ)
    (σ : F →ₐ[ℚ] ℂ) (imag : L) (himag : imag^2 = -1)
    (idx : Fin (k*(⌈X m^3⌉₊*d)) ≃ Fin k × Copies × Fin d)
    (M V : Fin k → Matrix (Fin d) (Fin d) ℂ) (hVM : ∀ t, V t * M t = 1)
    (h₀ : (Fin k → Fin d) → F)
    (hdir : globalFullTransform M (fun i => σ (h₀ i)) = direction)
    (ζ : F) (hζ : σ ζ = ZMod.stdAddChar (1 : ZMod (m^k))) (hroot : ζ ^ (m^k) = 1)
    (B b : ℝ) (hB : 1 ≤ B) (hB' : B ≤ (m:ℝ)^A) (hb : 1 ≤ b) (hb' : b ≤ (m:ℝ)^A)
    (hM : ∀ t i j, ‖M t i j‖ ≤ B) (hV : ∀ t i j, ‖V t i j‖ ≤ B)
    (hdv : ∀ i, (c₀:F)*h₀ i ∈ (integralClosure ℤ F).toSubring)
    (hall : ∀ ψ : F →+* ℂ, ∀ i, ‖ψ (h₀ i)‖ ≤ b) (hb₁ : b ≤ (m:ℝ)^power)
    (left : R₀ → BoundedFrequency d m → Matrix A₀ A₀ F)
    (corr : Matrix A₀ A₀ F) (bad : ℕ)
    (hdeleted : (bad:ℝ)*(smoothR m)^31 ≤ Fintype.card A₀)
    (hleft : ∀ (χ : G → G →* Fˣ), (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ∀ (r : R₀) (w : BoundedFrequency d m), ∃ L' E' : Matrix A₀ A₀ ℂ,
      (left r w).map σ.toRingHom = frequencyIdeal σ.toRingHom (fun _ => χ) divisionQ
        divisionQ_bijective (fun a => M a.1) (jetOrder m) r w + L' + E' ∧
      L'.rank ≤ bad ∧ ∀ i j, ‖E' i j‖ ≤ (2:ℝ)^(-((m:ℝ)*(smoothR m)^T)))
    (den : Ideal (𝓞 F)) (hne : den ≠ ⊥)
    (hlog : normalizedLogNorm den ≤ (m:ℝ)*(smoothR m)^u*Real.log 2)
    (hden : ∀ r w i j, IdealClears den ((left r w * corr) i j))
    (hsize : ∀ r w (τ : F →+* ℂ) i j, ‖τ ((left r w * corr) i j)‖ ≤ (2:ℝ)^((m:ℝ)*(smoothR m)^u))
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (m:ℝ)^e₁)
    (fw : Q484.Local.complexBallApproximation F)
    (ℓ a c : ℕ) (hl : 0 < ℓ) (hs : 1 ≤ smoothR m)
    (hn : ℓ * ⌊smoothR m⌋₊ ^ 40 ≤ m^k)
    (hc : 2+2*(c:ℝ) ≤ smoothR m)
    (ht : ((1-corr).rank:ℝ)*(smoothR m)^31 ≤ (Fintype.card A₀:ℝ)*(2*(c:ℝ))) :
    let R := ⌊smoothR m⌋₊
    let P := (m:ℝ)*D^(2*exponent d k)
    (3 * (ℓ * R ^ 40) : ℕ) ≤ P*(smoothR m)^C₀ →
    (∀ γ : F ≃ₐ[L] F, γ ≠ 1 →
      let τ := (orbitEmbedding σ γ).toRingHom
      ∃ U W : Fin k → Matrix (Fin d) (Fin d) ℂ,
      (∀ t, W t * U t = 1) ∧
      globalFullTransform U (fun i => τ (h₀ i)) = direction ∧
      (∀ t i j, ‖U t i j‖ ≤ (m:ℝ)^power) ∧
      (∀ t i j, ‖W t i j‖ ≤ (m:ℝ)^power) ∧
      ∀ r w,
      let basis := signedColumns (jetOrder m) (fun x : G => gridPoint (residuePoint ((g γ).val.mulVec x.toAdd)))
        (symbolDirections (U r.1)) (frequency (N := m^k) (fun i : JetIndex d (jetOrder m) => i.val))
      ∃ (inv : Matrix I₀ A₀ ℂ) (err : Matrix A₀ A₀ ℂ) (block Z : Matrix I₀ I₀ ℂ),
      inv * basis = 1 ∧
      inv * ((left r w).map τ - err) * basis = block + Z ∧
      (∀ x y, frequencyBox ℓ R x ≠ frequencyBox ℓ R y → block x y = 0) ∧
      Z.rank * R^31 ≤ a * Fintype.card A₀ ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ (2:ℝ)^(-(P*(smoothR m)^(2:ℝ))) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) block‖ ≤ 2^(P*(smoothR m)^C₀)) →
    ThreeModelAt L F k d m D e₁ power c₀ E ((2:ℝ)^30*a + 2^30*(2*c:ℕ)) C₀ u T A 1 S g direction := by
  intro R P hside boxes
  have pos : 0 < smoothR m := lt_of_lt_of_le zero_lt_one hs
  have hrank : (1-corr).rank * ⌊smoothR m⌋₊^31 ≤ (2*c) * Fintype.card A₀ := by
    have h := le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg ⌊smoothR m⌋₊) (Nat.floor_le pos.le) 31)
      (Nat.cast_nonneg (1-corr).rank)) ht
    rw [mul_comm (Fintype.card A₀ : ℝ)] at h
    exact_mod_cast h
  have hbad : ((bad + (1-corr).rank : ℕ):ℝ) ≤ 1*((smoothR m)^30)⁻¹*Fintype.card A₀ := by
    rw [one_mul, inv_mul_eq_div, le_div_iff₀ (pow_pos pos 30), Nat.cast_add]
    apply le_of_mul_le_mul_right _ pos
    rw [mul_assoc, ← pow_succ, add_mul]
    calc
      _ ≤ (Fintype.card A₀:ℝ) + (Fintype.card A₀:ℝ)*(2*(c:ℝ)) := add_le_add hdeleted ht
      _ = (Fintype.card A₀:ℝ)*(1+2*(c:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  exact three_division_model_at D e₁ power c₀ E C₀ u T A 1 S g direction σ imag himag
    idx M V hVM h₀ hdir ζ hζ hroot B b hB hB' hb hb' hM hV hdv hall hb₁ left corr bad
    hbad hleft den hne hlog hden hsize hfield fw ℓ a (2*c) hl hs hn hrank hside boxes

#print axioms threeShiftCorrectionN6
end Q484.MixedSlots
