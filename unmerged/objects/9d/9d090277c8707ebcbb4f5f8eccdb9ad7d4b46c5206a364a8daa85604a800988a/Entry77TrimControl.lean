import Q484.Katz.Entry77TrimBounds
open Q484.Mixed Q484.Local
open Q484.Signed Q484.Height
namespace Q484.Katz
open Q484.Crystal Q484.Readout Q484.JointCrystal Q484.Criterion Q484.HeightGrid
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext Q484.Tensor
open Q484.CompareFull NumberField MvPolynomial
open scoped Classical
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option Elab.async false

def Entry77TrimControl {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]
    (q : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ) (anchor : MarkIndex I J ⊕ Fin 5 → ℕ) (D c : ℕ) (C₀ : ℝ) : Prop :=
    ∀ (m : ℕ) (h : ∀ i, anchor i < m),
    let y : Node I J m := fun i => ⟨anchor i,h i⟩
    ∀ (L : Type) [Field L] [NumberField L],
      let k := 2 * degreeBound q
      ∀ {d N : ℕ} [NeZero N] {β G : Type} [Fintype β] [DecidableEq β]
      [Group G] [Fintype G] [DecidableEq G] (idx : Fin d → Col I J)
      (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
      [Fintype (Subtype P)] [DecidableEq (Subtype P)]
      (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (r J₁ J₀ : ℕ)
      {V : Type} (left : V → BoundedFrequency d r → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G)
          (MvPolynomial (MarkParam (Fin 2) Empty) L))
      (χ : (Fin k × β) → G → G →* Lˣ) (ζ : L) (freq : (Fin k × β) → G → Fin d → ZMod N)
      (d₀ : ℕ) (A H : ℝ), 0 ≤ A →
      (∀ v u i j, (left v u i j).totalDegree ≤ d₀) →
      (∀ v (τ : L →+* ℂ) u i j m, ‖τ ((left v u i j).coeff m)‖ ≤ A) →
      jointEnvelope (fun z => ∃ v u i j m, (left v u i j).coeff m = z) H →
      (∀ s, Function.Injective (χ s)) → ζ ^ N = 1 →
      ∃ E : Ideal (𝓞 L), E ≠ ⊥ ∧ normalizedLogNorm E ≤ H ∧
      let B := (Fintype.card (JetIndex d J₀ × G):ℝ) *
        (((d₀:ℝ)+1)^Fintype.card (MarkParam (Fin 2) Empty) * A)
      let w := fun i : Fin k → Fin d => MvPolynomial.map (algebraMap ℚ L) (entry77FullPoly entry77Idx q
        (fiveShears (fun i => ((y (.inr i)).val : ℚ))) (idx ∘ i))
      let repl := fun v => modelReplacement P full r J₁ J₀ (fun _ => left v) w χ ζ freq
      let T := J₁ + full.card * (r-1)
      let n := Fintype.card (Fin k × β → G) * c ^ T * T.factorial
      let den := E * Ideal.span {(n : 𝓞 L)}
      let degree := max d₀ (T*D)
      let b := max 1 (C₀ * ((degree+1:ℕ):ℝ)^D)
      let right := (1 + Fintype.card ↥(allSelections (Fin k) (β × Fin d)) *
          (Fintype.card (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β)) : ℝ) *
          b * (1 + J₀ : ℝ)^Fintype.card (Fin k × β)) ^ T
      let Y := Subtype P × ((RetainedBox full r J₁ × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))
      den ≠ ⊥ ∧ normalizedLogNorm den ≤ H + Real.log (n:ℝ) ∧
      (∀ v l a b, (repl v l a b).totalDegree ≤ degree) ∧
      (∀ v l a b, gridIdealClear den (repl v l a b)) ∧
      ∀ v (σ : L →ₐ[ℚ] ℂ) l i, ∑ j, nodeMass σ 1 (repl v l i j) ≤
        Fintype.card Y * (gridMassFactor (MarkParam (Fin 2) Empty) degree *
          max (B * ((degree+1:ℕ):ℝ)^d₀) right)

theorem entry77TrimControlExists {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]
    (q : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ) (anchor : MarkIndex I J ⊕ Fin 5 → ℕ) :
    ∃ (D c : ℕ) (C₀ : ℝ), 0 < c ∧ 1 ≤ C₀ ∧
    Entry77TrimControl q anchor D c C₀ := entry77TrimBounds q anchor
#print axioms entry77TrimControlExists
end Q484.Katz
