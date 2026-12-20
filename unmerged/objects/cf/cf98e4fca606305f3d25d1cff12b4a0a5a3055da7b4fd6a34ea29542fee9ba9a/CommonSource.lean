import Q484.QuantFull.MovingInverse
import Q484.QuantFull.InitialTransform
import Q484.QuantFull.SourceModel
namespace Q484.QuantTheta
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


open Q484.Main Filter
open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem pureJetBinary (e : Fin d ≃ Letter ι) (i : Fin k → Fin d) :
    pureCoordinates k (jetDirection ι F) (wordEquiv k e i) = 0 ∨
    pureCoordinates k (jetDirection ι F) (wordEquiv k e i) = 1 := by
  have h (a : Letter ι) : jetDirection ι F a = 0 ∨ jetDirection ι F a = 1 := by
    rcases a with _ | i | ij
    · exact Or.inr rfl
    · exact Or.inl rfl
    · change (1 : Matrix ι ι F) ij.1 ij.2 = 0 ∨ (1 : Matrix ι ι F) ij.1 ij.2 = 1
      simp only [Matrix.one_apply]
      split <;> simp
  unfold pureCoordinates
  by_cases hz : ∃ a, jetDirection ι F (wordEquiv k e i a) = 0
  · obtain ⟨a,ha⟩ := hz
    exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ a) ha)
  · exact Or.inr (Finset.prod_eq_one fun a _ => (h _).resolve_left (fun ha => hz ⟨a,ha⟩))

def CommonSource (L : Type) [Field L] [NumberField L] [NumberField F]
    [Algebra L F] [IsScalarTower ℚ L F]
    (θ D K₀ C₀ u T C : ℝ) (g : (F ≃ₐ[L] F) → (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ)
    (M : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ target : Prop, (∀ [Nonempty Copies] (σ : F →ₐ[ℚ] ℂ)
    (ζ : F) (hζ : σ ζ = ZMod.stdAddChar (1 : ZMod (m^k))) (hroot : ζ ^ (m^k) = 1)
    (left : R₀ → BoundedFrequency d m → Matrix A₀ A₀ F)
    (corr : Matrix A₀ A₀ F) (bad : ℕ)
    (hbad : ((bad + (1-corr).rank : ℕ):ℝ) ≤ C*((smoothR m)^30)⁻¹*Fintype.card A₀)
    (hleft : ∀ (χ : G → G →* Fˣ), (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ∀ (r : R₀) (w : BoundedFrequency d m), ∃ L' E' : Matrix A₀ A₀ ℂ,
      (left r w).map σ.toRingHom = frequencyIdeal σ.toRingHom (fun _ => χ) divisionQ
        divisionQ_bijective (fun _ => M) (jetOrder m) r w + L' + E' ∧
      L'.rank ≤ bad ∧ ∀ i j, ‖E' i j‖ ≤ (2:ℝ)^(-((m:ℝ)*(smoothR m)^T)))
    (den : Ideal (𝓞 F)) (hne : den ≠ ⊥)
    (hlog : normalizedLogNorm den ≤ (m:ℝ)*(smoothR m)^u*Real.log 2)
    (hden : ∀ r w i j, IdealClears den ((left r w * corr) i j))
    (hsize : ∀ r w (τ : F →+* ℂ) i j, ‖τ ((left r w * corr) i j)‖ ≤ (2:ℝ)^((m:ℝ)*(smoothR m)^u))
    (ℓ a a₁ : ℕ) (hl : 0 < ℓ) (hs : 1 ≤ smoothR m)
    (hn : ℓ * ⌊smoothR m⌋₊ ^ 40 ≤ m^k)
    (hrank : (1-corr).rank * ⌊smoothR m⌋₊^31 ≤ a₁ * Fintype.card A₀)
    (hK : K₀ = (2:ℝ)^30*a + 2^30*a₁),
    let R := ⌊smoothR m⌋₊
    let P := (m:ℝ)*D^((1+θ)*exponent d k)
    (3 * (ℓ * R ^ 40) : ℕ) ≤ P*(smoothR m)^C₀ →
    (∀ γ : F ≃ₐ[L] F, γ ≠ 1 →
      let τ := (orbitEmbedding σ γ).toRingHom
      ∀ r w,
      let basis := signedColumns (jetOrder m) (fun x : G => gridPoint (residuePoint ((g γ).val.mulVec x.toAdd)))
        (symbolDirections M) (frequency (N := m^k) (fun i : JetIndex d (jetOrder m) => i.val))
      ∃ (inv : Matrix I₀ A₀ ℂ) (err : Matrix A₀ A₀ ℂ) (block Z : Matrix I₀ I₀ ℂ),
      inv * basis = 1 ∧
      inv * ((left r w).map τ - err) * basis = block + Z ∧
      (∀ x y, frequencyBox ℓ R x ≠ frequencyBox ℓ R y → block x y = 0) ∧
      Z.rank * R^31 ≤ a * Fintype.card A₀ ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ (2:ℝ)^(-(P*(smoothR m)^(2:ℝ))) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) block‖ ≤ 2^(P*(smoothR m)^C₀)) →
    target) → target


theorem commonSource_orbit (k : ℕ) (e : Fin d ≃ Letter ι) {τ : ℂ} {U : Matrix ι ι ℂ}
    (hτ : τ ≠ 0) (hu : U.det ≠ 0) (v : ι → ℂ) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^k)] {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F]
    [Algebra L F] [IsScalarTower ℚ L F]
    (imag : L), imag^2 = -1 → ∀ {θ D K₀ C₀ u T C : ℝ}
      {g : (F ≃ₐ[L] F) → (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ},
    CommonSource L θ D K₀ C₀ u T C g ((periodDiagonal τ U * jetMatrix v).submatrix e e)ᵀ →
    OrbitSource L θ D 1 1 K₀ C₀ u T 1 C g (periodVector τ U v ∘ e) := by
  obtain ⟨V,B,hVM,hB,hM,hV⟩ := movingInverse e hτ hu v
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)] with m hm
  intro nz L F _ _ _ _ _ _ imag himag θ D K₀ C₀ u T C g source
  apply source
  intro ne σ ζ hζ hroot left corr bad hbad hleft den hne hlog hden hsize ℓ a a₁ hl hs hn hrank hK R P hside boxes
  let idx : Fin (k*(⌈X m^3⌉₊*d)) ≃ Fin k × Fin ⌈X m^3⌉₊ × Fin d :=
    Fintype.equivOfCardEq (by simp)
  let M := ((periodDiagonal τ U * jetMatrix v).submatrix e e)ᵀ
  intro target run
  refine run σ imag himag idx (fun _ => M) (fun _ => V) (fun _ => hVM)
    (fun i => pureCoordinates k (jetDirection ι F) (wordEquiv k e i))
    (initialTransform k e σ τ U v) ζ hζ hroot B 1 hB (by simpa using hm) le_rfl
    (by simpa using hB.trans hm) (fun _ => hM) (fun _ => hV) ?_ ?_ (by simpa using hB.trans hm)
    left corr bad hbad hleft den hne hlog hden hsize ℓ a a₁ hl hs hn hrank hK hside ?_
  · intro i
    rcases pureJetBinary (F:=F) e i with he | he <;> simp [he]
  · intro ψ i
    rcases pureJetBinary (F:=F) e i with he | he <;> simp [he]
  · intro γ hγ
    exact ⟨fun _ => M,fun _ => V,fun _ => hVM,initialTransform k e (orbitEmbedding σ γ) τ U v,
      fun _ i j => by simpa only [pow_one] using (hM i j).trans hm,fun _ i j => by simpa using (hV i j).trans hm,boxes γ hγ⟩

#print axioms commonSource_orbit
end Q484.QuantTheta
