import Q484.MixedFull.DivisionNode
namespace Q484.QuantTheta
open Q484.Mixed
open Q484.CompareFull Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512
set_option maxRecDepth 2304
variable {F : Type} [Field F]
variable {k d m : ℕ} [NeZero (m^k)]
local notation "G" => Multiplicative (Fin d → ZMod (m^k))
local notation "Copies" => Fin ⌈(X m)^3⌉₊
local notation "R₀" => (Fin k × Copies)
local notation "A₀" => (JetIndex d (jetOrder m) × G)
local notation "I₀" => (JetIndex d (jetOrder m) × (Fin d → Fin (m^k)))

open Q484.ChartPhysical Q484.FourierCut

open Q484.Local
set_option backward.isDefEq.respectTransparency false in
theorem divisionNodeAt {L Vars : Type} [Field L] [Algebra L F] [Algebra L ℂ] [Fintype Vars]
    (D : ℕ) (θ E accuracy : ℝ) (power : ℕ) (K C extra : ℝ)
    (g : (F ≃ₐ[L] F) → (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ) (γ : F ≃ₐ[L] F)
    (φ : F →ₐ[L] ℂ) (σ : F →+* ℂ) (χ : G → G →* Fˣ)
    (tensor : (Fin k → Fin d) → MvPolynomial Vars L) (x : Vars → ℤ) (ζ : F)
    (perm : Equiv.Perm A₀) (raw : R₀ → BoundedFrequency d m → Matrix A₀ A₀ (MvPolynomial Vars F))
    (R U : Matrix A₀ A₀ F) (lift : R₀ → BoundedFrequency d m → Matrix A₀ A₀ F)
    (M V : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hχ : Function.Injective χ)
    (hζ : σ ζ = ZMod.stdAddChar (1 : ZMod (m^k))) (hroot : ζ ^ (m^k) = 1)
    (hval : ∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (hVM : ∀ t, V t * M t = 1)
    (hh : ∀ i, ‖algebraMap L ℂ (MvPolynomial.eval (fun j => (x j : L)) (tensor i))‖ ≤ (m:ℝ)^power)
    (hM : ∀ t i j, ‖M t i j‖ ≤ (m:ℝ)^power)
    (hV : ∀ t i j, ‖V t i j‖ ≤ (m:ℝ)^power)
    (ℓ a a₁ deleted : ℕ) (hl : 0 < ℓ) (hs : 1 ≤ smoothR m)
    (hn : ℓ * ⌊smoothR m⌋₊ ^ 40 ≤ m^k) (ha : (2:ℝ)^30 * a ≤ K)
    (ha₁ : (2:ℝ)^30*a₁ ≤ extra)
    (hb : (deleted + (1-R).rank + 2*(1-U).rank) * ⌊smoothR m⌋₊^31 ≤ a₁ * Fintype.card A₀) :
    let X₀ := fun (j : Vars) => (x j : F)
    let h₁ := fun (i : Fin k → Fin d) => MvPolynomial.eval X₀ (MvPolynomial.map (algebraMap L F) (tensor i))
    let left := fun (r : R₀) (w : BoundedFrequency d m) => (waveShear perm (raw r w)).map (MvPolynomial.eval X₀)
    let corrected := fun (r : R₀) (w : BoundedFrequency d m) => (rightGrid perm (raw r w) U (lift r w)).map (MvPolynomial.eval X₀)
    let P := (m:ℝ)*(D:ℝ)^((1+θ)*exponent d k)
    (∀ (r : R₀) (w : BoundedFrequency d m), ((corrected r w).map φ.toRingHom - (left r w).map φ.toRingHom).rank ≤
      deleted + (1-R).rank + 2*(1-U).rank) →
    (3 * (ℓ * ⌊smoothR m⌋₊ ^ 40) : ℕ) ≤ P*(smoothR m)^C →
    (∀ (r : R₀) (u : BoundedFrequency d m),
      let basis := signedColumns (jetOrder m) (fun x : G => gridPoint (residuePoint ((g γ).val.mulVec x.toAdd)))
        (symbolDirections (M r.1)) (frequency (N := m^k) (fun i : JetIndex d (jetOrder m) => i.val))
      ∃ (inv : Matrix I₀ A₀ ℂ) (err : Matrix A₀ A₀ ℂ) (B Z : Matrix I₀ I₀ ℂ),
      inv * basis = 1 ∧
      inv * ((left r u).map φ.toRingHom - err) * basis = B + Z ∧
      (∀ x y, frequencyBox ℓ ⌊smoothR m⌋₊ x ≠ frequencyBox ℓ ⌊smoothR m⌋₊ y → B x y = 0) ∧
      Z.rank * ⌊smoothR m⌋₊^31 ≤ a * Fintype.card A₀ ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ (2:ℝ)^(-(P*(smoothR m)^(max (E+3) accuracy + 4))) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ 2^(P*(smoothR m)^C)) →
    ∃ δ : F ≃ₐ[L] F, LocalModel ((D:ℝ)^((1+θ)/2)) E (some accuracy) power (K + extra) C (g δ) (sampleDirection tensor x M)
      φ.toRingHom divisionQ (fun _ => χ) h₁ ζ corrected := by
  intro X₀ h₁ left corrected P hrank hside boxes
  have hP : (m:ℝ)*((D:ℝ)^((1+θ)/2))^(2*exponent d k) = P := by
    rw [← Real.rpow_mul (Nat.cast_nonneg D)]
    dsimp [P]
    congr 2
    ring
  refine ⟨γ,?_⟩
  apply division_node (k := k) (d := d) (m := m) ((D:ℝ)^((1+θ)/2)) E accuracy power K C extra
    (g γ) φ σ χ tensor x ζ perm raw R U lift M V hχ hζ hroot hval hVM hh hM hV
    ℓ a a₁ deleted hl hs hn ha ha₁ hb hrank
  · rw [hP]
    exact hside
  · rw [hP]
    exact boxes

end Q484.QuantTheta
