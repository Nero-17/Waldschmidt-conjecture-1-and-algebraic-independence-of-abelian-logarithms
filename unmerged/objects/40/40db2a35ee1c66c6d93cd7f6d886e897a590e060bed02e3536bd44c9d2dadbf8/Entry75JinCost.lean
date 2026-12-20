import Q484.JointCrystal.Entry75JinReceive
import Q484.SingleCrystal.StreamLetterIdeal
import Q484.HeightFull.ChosenMeasuredDen
namespace Q484.CompareFull
open Q484.Tensor Q484.Readout
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext
open Q484.HeightGrid Q484.Crystal Q484.Criterion Q484.Signed Q484.Height MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

variable {r d N : ℕ} [NeZero N] {β G K I J : Type} [Fintype β] [DecidableEq β]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    (P : (↥(allSelections (Fin (r)) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin (r)) (β × Fin d))ᶜ) ⊕ (Fin (r) → β))) (m J₁ J₀ : ℕ)
    (χ : (Fin (r) × β) → G → G →* Kˣ) (ζ : K) (q : (Fin (r) × β) → G → Fin d → ZMod N)



local notation "Rows" => Subtype P × ((RetainedBox full m J₁ × (Fin (r) × β → G)) × (Fin (r) × β → JetIndex d J₀))
open scoped NumberField
open Q484.Local Q484.Upper Q484.MovingCompare
theorem entry75JinCost
    {ι κ : Type} (e : Fin d ≃ Q484.Crystal.Col ι κ)
    (raw : BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (corr : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (Z : SingleAlphabet (Fin (r) × β) d m → Matrix Rows Rows K)
    (hZ : ∀ l, Z l = singleLetters (RetainedBox full m J₁) (Subtype P) (fun _ u => raw u * corr)
      (jetRight χ q full J₁ J₀ (movingDirection β
        (fun v => pureCoordinates (r) (Q484.JointCrystal.jetDirection ι κ K ∘ e) v)) ζ P m) l)
    (hχ : ∀ s, Function.Injective (χ s)) (hroot : ζ ^ N = 1)
    {costU arch archR : ℝ}
    (henv : jointEnvelope (fun z => ∃ u i j, (raw u * corr) i j = z) costU)
    (harch : ∀ (τ : K →+* ℂ) u i j, ‖τ ((raw u * corr) i j)‖ ≤ (2:ℝ)^arch)
    (hR : (1 + Fintype.card ↥(allSelections (Fin r) (β × Fin d)) *
      (Fintype.card (↥((fullSelectionIndices (Fin r) (β × Fin d))ᶜ) ⊕ (Fin r → β)) : ℝ) *
      (1 + J₀ : ℝ)^Fintype.card (Fin r × β)) ^ (J₁ + full.card * (m-1)) ≤ (2:ℝ)^archR) :
    ∃ D : Ideal (𝓞 K), D ≠ ⊥ ∧ normalizedLogNorm D ≤ costU +
        Real.log ((Fintype.card (Fin r × β → G) * (J₁ + full.card * (m-1)).factorial : ℕ) : ℝ) ∧
      (∀ s i j, IdealClears D (Z s i j)) ∧
      ∀ s (σ : K →+* ℂ) i j, ‖σ (Z s i j)‖ ≤ (2:ℝ)^(max (max arch archR) 0) := by
  let h₀ := fun j : Fin r → Fin d => pureCoordinates r (Q484.JointCrystal.jetDirection ι κ K ∘ e) j
  have hh (j) : h₀ j = 0 ∨ h₀ j = 1 := jinPureZeroOne (K:=K) e j
  have hv := movingDirectionEntry β h₀ (fun x => x = 0 ∨ x = 1) (.inl rfl) (.inr rfl) hh
  have h := jetLetterIdeal (c₀:=1) (b:=1) (archR:=archR) χ q full J₁ J₀
    (movingDirection β h₀) ζ P m hχ hroot
    (by intro i j; rcases hv i j with h|h <;> simp [h])
    (by intro ψ i j; rcases hv i j with h|h <;> simp [h]) zero_le_one Nat.one_pos
    raw corr henv harch (by simpa only [mul_one] using hR)
  obtain ⟨D,hD,hn,hd,ha⟩ := h
  refine ⟨D,hD,?_,?_,?_⟩
  · simpa only [one_pow,mul_one] using hn
  · intro s i j
    rw [hZ]
    exact hd s i j
  · intro s σ i j
    rw [hZ]
    exact ha s σ i j

#print axioms entry75JinCost
end
end Q484.CompareFull
