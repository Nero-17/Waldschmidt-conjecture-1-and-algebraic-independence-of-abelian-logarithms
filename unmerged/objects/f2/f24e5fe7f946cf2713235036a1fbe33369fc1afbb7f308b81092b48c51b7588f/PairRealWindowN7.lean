import Q484.JointCrystal.PairWindowActualN7
import Q484.JointCrystal.PairRealMatrixN7
open Q484.Criterion Q484.Tensor Q484.Scales
noncomputable section
namespace Q484.JointCrystal
open Q484.Upper Q484.Height Q484.Crystal
open Q484.Smooth Q484.Stopping Q484.Main
open Q484.Corners Q484.Compression Q484.Readout Q484.Arch Matrix
open scoped Classical Fin.CommRing
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 40000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {β K : Type} [Field K] [NumberField K] {k₁ : ℕ}
    [Fintype β] [DecidableEq β]
    {d N k : ℕ} [NeZero N]

    {Γ I : Type} [Group Γ] [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))]
    (h : Fin d ≃ Col I (PairIndex I))
    (ρ : Γ →* CoordinateAut (Col I (PairIndex I)) N)
    (M₁ : Matrix (Fin d) (Fin d) ℂ)
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "P₁" => ↥((fullSelectionIndices (Fin k₁) (β × Fin d))ᶜ)
local notation "F₁" => (collapsedFull P₁ ((Fin k₁) → β))
local notation "S₁" => allSelections (Fin k₁) (β × Fin d)
local notation "ι₀" => (Fin k₁ → Col I (PairIndex I))
open Q484.MovingCompare Q484.CompareFull Q484.Spectral Q484.Local Q484.Mixed Q484.Quant
theorem pairRealWindowN7 (m J : ℕ) (S₀ : AddSubgroup (((Fin k₁) → Col I (PairIndex I)) → ZMod N)) {L₀ : Type} [Field L₀] [NumberField L₀] [Algebra L₀ K] (τ : K →ₐ[ℚ] ℂ) (ζ : Kˣ) (hζ : (ζ : K) ^ N = 1)
    (h₀ : τ (ζ : K) = Complex.exp (2 * Real.pi * Complex.I / N))
    (e : Fin k ≃ (Fin k₁) × β × Fin d)
    (J₀ side : ℕ) (x P Wmax : ℝ)
    (σ : Γ → K ≃ₐ[L₀] K)
    (m₀ : ℕ) (U : BoundedFrequency d m₀ → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K) :
    ∀ χ₀ : G → G →* Kˣ, Function.Injective χ₀ → (∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b) →
    let label : G ≃ (Fin d → ZMod N) := ⟨Multiplicative.toAdd, Multiplicative.ofAdd,
      fun _ => rfl, fun _ => rfl⟩
    let ψ := fun g : Γ => (orbitEmbedding τ (σ g)).toRingHom
    (∀ a y, χ₀ a y = ζ ^ (dotProduct (label a) (label y)).val) →
    (∀ g : Γ,
      let π := pairOrbitPermN7 label (curveBoxMatrix h ρ g)
      ∀ u, (U u).map (σ g) = (U u).submatrix (productPerm d J₀ π) (productPerm d J₀ π)) →
    ∀ (bad₀ : ℕ) (ε : ℝ),
    (∀ a u, ∃ H E : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (U u).map τ.toRingHom = frequencyIdeal τ.toRingHom (fun _ : Fin k₁ × β => χ₀)
        (fun _ => label) (fun _ => label.bijective) (fun _ => M₁) J₀ a u + H + E ∧
      H.rank ≤ bad₀ ∧ ∀ i j, ‖E i j‖ ≤ ε) →
    ∃ w : ↥(allSelections (Fin k₁) (β × Fin d)) → P₁ ⊕ ((Fin k₁) → β) → K,
    (∀ τ : K →+* ℂ, ∀ c j, τ (w c j) = expandMatrix (fullSelectionIndices (Fin k₁) (β × Fin d))
      (fullDirectionMatrix β (pureCoordinates k₁ (jetDirection I (PairIndex I) ℂ ∘ h))) c j) ∧
    (∀ i j, ((1 : ℕ) : K) * w i j ∈ (integralClosure ℤ K).toSubring) ∧
    (∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (w i j)‖ ≤ 1) ∧
    let e₀ := (targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin k₁)) h)).toAddMonoidHom
    let P₀ := allowedLabels β (S₀.map e₀ : Set _)
    let χ := fun _ : (Fin k₁) × β => χ₀
    let Q₀ := fun _ : (Fin k₁) × β => fun x : G => x.toAdd
    let A := letterBlocks P₀ F₁ m J J₀ (pairWindowLetterN7 e) pairWindowSignN7 (pairWindowBlocksN7 e U) w χ (ζ : K) Q₀
    let M₀ := fun _ : Fin k₁ => M₁
    let direction := pureCoordinates k₁ (jetDirection I (PairIndex I) ℂ ∘ h)
    let R := ⌈x⌉₊
    let tol := (2:ℝ)^(-3*P)
    ∀ g₀ : Γ,
    let Sg := S₀.map (wordRepresentation k₁ ρ g₀).toAddEquiv.toAddMonoidHom
    ∃ κ : (ZMod N)ˣ, ψ g₀ (ζ : K) = ZMod.stdAddChar κ.val ∧
    ψ g₀ (ζ : K) = Complex.exp (2 * Real.pi * Complex.I / N) ^ κ.val.val ∧
    ∃ p : Subtype P₀ ≃ Subtype (allowedLabels β (Sg.map e₀ : Set _)),
      (∀ l, (p l).val = globalRelabel κ ((curveBoxMatrix h ρ g₀).val) l.val) ∧
    ∀ (bad L : ℕ) (C : ℝ),
    bad * R ^ 8 ≤ Fintype.card G →
    4 * R^3 * Fintype.card (Fin k₁ × β) ≤ R^8 →
    0 < side → side ≤ N → 4 * R^3 * (4*k*L) ≤ side →
    1 ≤ Wmax → (∀ i, (∑ j, ‖M₁ i j‖) ≤ C) → 0 ≤ ε →
    (Fintype.card (Fin k₁ × β) : ℝ) * ε * (Real.exp ((d:ℝ)*(C*m₀)) + ε)^(Fintype.card (Fin k₁ × β) - 1) ≤ tol →
    bad₀ ≤ bad * (jetIndices d J₀).card →
    m₀ ≤ L →
    BoxFiber (m := m) (J := J) (J₀ := J₀) («G» := G) (k := k)
      (Equiv.arrowCongr (Equiv.refl (Fin k₁)) h) Sg pairWindowSignN7 P₀ (ψ g₀) A (fun l => boundedLetter m₀ l.2) M₀ direction side R tol Wmax := by
  intro χ₀ hinj hχ label ψ hchar tr bad₀ ε base
  obtain ⟨w,hw,hden,hall,H⟩ :=
    pairWindowActualN7 h ρ M₁ m J S₀ τ.toRingHom (ζ : K) hζ h₀ e J₀ side x P Wmax ψ m₀ U χ₀ hinj hχ
  refine ⟨w,hw,hden,hall,?_⟩
  intro e₀ P₀ χ Q₀ A M₀ direction R tol g₀ Sg
  obtain ⟨κ,hζ',he,p,hp,run⟩ := H g₀
  refine ⟨κ,hζ',he,p,hp,?_⟩
  intro bad L C hbad hr hside hs hb hwmax hM hε hδ hrank hm
  refine run bad bad₀ L C ε hbad hr hside hs hb hwmax hM hε hδ ?_ hrank hm
  have hk : σ g₀ (ζ : K) = (ζ : K) ^ κ.val.val := by
    apply τ.injective
    rw [map_pow, show τ.toRingHom (ζ : K) = Complex.exp (2 * Real.pi * Complex.I / N) from h₀]
    exact he
  let T := curveBoxMatrix h ρ g₀
  let qG := fun _ : Fin k₁ × β => curveBoxDual (T).val (T).isUnit κ
  let hqG := fun _ : Fin k₁ × β => curveBoxDual_bijective (T).val (T).isUnit κ
  refine pairChartDualN7 τ (σ g₀) (pairOrbitPermN7 label T) ζ κ hk χ₀ label hchar qG hqG
    hζ T (pairOrbitPermLabelN7 label T) ?_ M₁ U (tr g₀) ε base
  intro r a
  have eq : Matrix.vecMul (qG r a) T.val = κ.val • label a := by
    funext j
    exact curveBoxDual_matrix T.val T.isUnit κ a j
  have mul := congrArg (fun v => Matrix.vecMul v (↑(T⁻¹) : Matrix (Fin d) (Fin d) (ZMod N))) eq
  change Matrix.vecMul (Matrix.vecMul (qG r a) T.val) (↑(T⁻¹) : Matrix (Fin d) (Fin d) (ZMod N)) =
    Matrix.vecMul (κ.val • label a) (↑(T⁻¹) : Matrix (Fin d) (Fin d) (ZMod N)) at mul
  rw [Matrix.vecMul_vecMul, show T.val * (↑(T⁻¹) : Matrix (Fin d) (Fin d) (ZMod N)) = 1
    from T.val_inv, Matrix.vecMul_one, Matrix.smul_vecMul] at mul
  rw [Matrix.smul_mulVec, Matrix.mulVec_transpose]
  exact mul

#print axioms pairRealWindowN7
end Q484.JointCrystal


