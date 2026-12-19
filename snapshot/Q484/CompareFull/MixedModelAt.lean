import Q484.MixedFull.DivisionAt
import Q484.CompareFull.MixedOrigin
import Q484.CompareFull.MixedPeriod
import Q484.CompareFull.AutoFrequency
import Q484.Smooth.GlobalCosetDirection
namespace Q484.CompareFull
open Q484.Mixed Filter
open Q484.CompareFull Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

open Q484.ChartPhysical Q484.FourierCut
open Q484.OneEquation Q484.TraceComplex Q484.OnePlaceFull Q484.ExtensionsFull
open scoped NumberField Matrix
theorem mixedModelAt {I : Type} [Fintype I] [DecidableEq I] {d : ℕ}
    (index : Fin d ≃ Q484.Main.Letter I) (ω : ℂ) (U : Matrix I I ℂ) (v : I → ℂ)
    (hω : ω ≠ 0) (hU : IsUnit U.det) (k : ℕ) :
    ∀ᶠ m : ℕ in atTop,
    let Copies := Fin ⌈(X m)^3⌉₊
    let R₀ := Fin k × Copies
    let G := Multiplicative (Fin d → ZMod (m^k))
    let A₀ := JetIndex d (jetOrder m) × G
    let I₀ := JetIndex d (jetOrder m) × (Fin d → Fin (m^k))
    let M := mixedPeriod index ω U v
    ∀ [NeZero (m^k)] {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F]
    [Algebra L F] [IsScalarTower ℚ L F]
    (D : ℝ) (e₁ : ℕ) (E C₀ u T C : ℝ)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k)))
    (g : (F ≃ₐ[L] F) → (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ)
    (σ : F →ₐ[ℚ] ℂ) (imag : L) (himag : imag^2 = -1)
    (ζ : F) (hζ : σ ζ = ZMod.stdAddChar (1 : ZMod (m^k))) (hroot : ζ ^ (m^k) = 1)
    (left : R₀ → BoundedFrequency d m → Matrix A₀ A₀ F)
    (corr : Matrix A₀ A₀ F) (bad : ℕ)
    (hbad : ((bad + (1-corr).rank : ℕ):ℝ) ≤ C*((smoothR m)^30)⁻¹*Fintype.card A₀)
    (hleft : ∀ (r : R₀) (w : BoundedFrequency d m), ∃ L' E' : Matrix A₀ A₀ ℂ,
      (left r w).map σ.toRingHom = autoFrequency (m^k) (fun _ : Fin k => M) (jetOrder m) r w + L' + E' ∧
      L'.rank ≤ bad ∧ ∀ i j, ‖E' i j‖ ≤ (2:ℝ)^(-((m:ℝ)*(smoothR m)^T)))
    (den : Ideal (𝓞 F)) (hne : den ≠ ⊥)
    (hlog : normalizedLogNorm den ≤ (m:ℝ)*(smoothR m)^u*Real.log 2)
    (hden : ∀ r w i j, IdealClears den ((left r w * corr) i j))
    (hsize : ∀ r w (τ : F →+* ℂ) i j, ‖τ ((left r w * corr) i j)‖ ≤ (2:ℝ)^((m:ℝ)*(smoothR m)^u))
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (m:ℝ)^e₁)
    (fw : Q484.Local.complexBallApproximation F)
    (ℓ a a₁ : ℕ) (hl : 0 < ℓ) 
    (hn : ℓ * ⌊smoothR m⌋₊ ^ 40 ≤ m^k)
    (hrank : (1-corr).rank * ⌊smoothR m⌋₊^31 ≤ a₁ * Fintype.card A₀),
    let R := ⌊smoothR m⌋₊
    let P := (m:ℝ)*D^(2*exponent d k)
    (3 * (ℓ * R ^ 40) : ℕ) ≤ P*(smoothR m)^C₀ →
    (∀ γ : F ≃ₐ[L] F, γ ≠ 1 →
      let τ := (orbitEmbedding σ γ).toRingHom
      ∀ (r : R₀) (w : BoundedFrequency d m),
      let basis := signedColumns (jetOrder m) (fun x : G => gridPoint (residuePoint ((g γ).val.mulVec x.toAdd)))
        (symbolDirections M) (Q484.Arch.frequency (N := m^k) (fun i : JetIndex d (jetOrder m) => i.val))
      ∃ (inv : Matrix I₀ A₀ ℂ) (err : Matrix A₀ A₀ ℂ) (block Z : Matrix I₀ I₀ ℂ),
      inv * basis = 1 ∧
      inv * ((left r w).map τ - err) * basis = block + Z ∧
      (∀ x y, frequencyBox ℓ R x ≠ frequencyBox ℓ R y → block x y = 0) ∧
      Z.rank * R^31 ≤ a * Fintype.card A₀ ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ (2:ℝ)^(-(P*(smoothR m)^(2:ℝ))) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) block‖ ≤ 2^(P*(smoothR m)^C₀)) →
    ModelAt L F k d m D e₁ 1 1 E ((2:ℝ)^30*a + 2^30*a₁) C₀ u T 1 C S g
      (periodVector ω U v ∘ index) := by
  obtain ⟨W,hW⟩ := mixedPeriod_leftInverse index ω U v hω hU
  have large (B : Matrix (Fin d) (Fin d) ℂ) : ∀ᶠ m : ℕ in atTop,
      ∀ i j, ‖B i j‖ ≤ (m:ℝ) := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    exact tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [large (mixedPeriod index ω U v), large W, eventually_gt_atTop 1,
    smooth_top.eventually (eventually_ge_atTop 1)] with m hM hV hm hs
  intro Copies R₀ G A₀ I₀ M nz L F _ _ _ _ _ _ D e₁ E C₀ u T C S g σ imag himag ζ hζ hroot
    left corr bad hbad hleft den hne hlog hden hsize hfield fw ℓ a a₁ hl hn hrank R P hside boxes
  have hm' : 1 < (m:ℝ) := by exact_mod_cast hm
  have hx : 0 < X m := div_pos (Real.log_pos hm') (Real.log_pos (by norm_num))
  let _ : Nonempty Copies := ⟨⟨0,Nat.ceil_pos.mpr (by positivity)⟩⟩
  let idx : Fin (k*(⌈X m^3⌉₊*d)) ≃ Fin k × Copies × Fin d :=
    (Fintype.equivFinOfCardEq (by simp [Copies])).symm
  let h₀ := fun i : Fin k → Fin d => ∏ a, jetDirection I F (index (i a))
  obtain ⟨hdv,hall,himage⟩ := mixedOrigin index F k
  have hdir (ψ : F →+* ℂ) :
      globalFullTransform (fun _ : Fin k => M) (fun i => ψ (h₀ i)) =
        fun x => ∏ t, (periodVector ω U v ∘ index) (x t) := by
    rw [funext (himage ψ)]
    funext i
    rw [globalFullTransform_pure (fun _ : Fin k => M) (fun _ j => jetDirection I ℂ (index j)) i]
    exact Finset.prod_congr rfl fun t _ => congrFun (mixedPeriod_image index ω U v) (i t)
  refine division_model_at D e₁ 1 1 E C₀ u T 1 C S g (periodVector ω U v ∘ index)
    σ imag himag idx (fun _ => M) (fun _ => W) (fun _ => hW) h₀ (hdir σ.toRingHom)
    ζ hζ hroot m 1 hm'.le (by simp) le_rfl (by simpa using hm'.le) (fun _ => hM) (fun _ => hV)
    (by simpa only [Nat.cast_one] using hdv) hall (by simpa using hm'.le)
    left corr bad hbad ?_ den hne hlog hden hsize hfield fw ℓ a a₁ hl hs hn hrank hside ?_
  · intro χ hval r w
    rw [frequencyIdeal_eq_auto σ ζ hζ χ hval (fun _ : Fin k => M) (jetOrder m) r w]
    exact hleft r w
  · intro γ hγ
    refine ⟨fun _ => M,fun _ => W,fun _ => hW,hdir (orbitEmbedding σ γ).toRingHom,?_,?_,boxes γ hγ⟩
    · simpa using (show ∀ _ : Fin k, ∀ i j, ‖M i j‖ ≤ (m:ℝ) from fun _ => hM)
    · simpa using (show ∀ _ : Fin k, ∀ i j, ‖W i j‖ ≤ (m:ℝ) from fun _ => hV)
#print axioms mixedModelAt
end Q484.CompareFull
