import Q484.Katz.Entry77FullBounds
import Q484.Katz.Entry77FullDen
import Q484.CompareFull.ModelDegree
import Q484.HeightFull.ChosenModelIdeal
namespace Q484.Katz
open Q484.Crystal Q484.Readout Q484.JointCrystal Q484.Criterion Q484.HeightGrid
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext Q484.Tensor
open Q484.CompareFull NumberField MvPolynomial
open scoped Classical
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option Elab.async false

theorem entry77ModelPrice {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]
    (q : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ) {m : ℕ} (y : Node I J m) :
    ∃ D c : ℕ, 0 < c ∧
    ∀ (L : Type) [Field L] [NumberField L],
      let k := 2 * degreeBound q
      ∀ {d N : ℕ} [NeZero N] {β G : Type} [Fintype β] [DecidableEq β]
      [Group G] [Fintype G] [DecidableEq G] (idx : Fin d → Col I J)
      (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
      [Fintype (Subtype P)] [DecidableEq (Subtype P)]
      (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (r J₁ J₀ : ℕ)
      (left : (Fin k × β) → BoundedFrequency d r → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G)
          (MvPolynomial (MarkParam (Fin 2) Empty) L))
      (χ : (Fin k × β) → G → G →* Lˣ) (ζ : L) (freq : (Fin k × β) → G → Fin d → ZMod N)
      (d₀ : ℕ) (E : Ideal (𝓞 L)), E ≠ ⊥ →
      (∀ t u i j, (left t u i j).totalDegree ≤ d₀) →
      (∀ t u i j, gridIdealClear E (left t u i j)) → ζ ^ N = 1 →
      let w := fun i : Fin k → Fin d => MvPolynomial.map (algebraMap ℚ L) (entry77FullPoly entry77Idx q
        (fiveShears (fun i => ((y (.inr i)).val : ℚ))) (idx ∘ i))
      let repl := modelReplacement P full r J₁ J₀ left w χ ζ freq
      let T := J₁ + full.card * (r-1)
      let n := Fintype.card (Fin k × β → G) * c ^ T * T.factorial
      let den := E * Ideal.span {(n : 𝓞 L)}
      den ≠ ⊥ ∧ normalizedLogNorm den = normalizedLogNorm E + Real.log (n:ℝ) ∧
      (∀ l a b, (repl l a b).totalDegree ≤ max d₀ (T*D)) ∧
      ∀ l a b, gridIdealClear den (repl l a b) := by
  obtain ⟨D,_,_,bound⟩ := entry77FullBounds q y
  obtain ⟨c,hc,clear⟩ := entry77FullDen q y
  refine ⟨D,c,hc,?_⟩
  intro L _ _ k d N nn β G fb db gg fg dg idx P fp dp full r J₁ J₀ left χ ζ freq
  intro d₀ E he hd hl hroot w repl T n den
  have hw (j : Fin k → Fin d) : clearsGrid c (w j) := by
    simpa only [map_natCast, clearsGrid] using
      (clear L (idx ∘ j)).integralLift (Ideal.subset_span (Set.mem_singleton (c : 𝓞 L)))
  obtain ⟨hne,hnorm,hclear⟩ := chosenModelIdeal P full r J₁ J₀ left w χ ζ freq hc he hl hw hroot
  refine ⟨hne,hnorm,?_,hclear⟩
  exact modelReplacement_degree_max P full r J₁ J₀ left w χ ζ freq hd
    (fun i => (bound L (IsAlgClosed.lift : L →ₐ[ℚ] ℂ) (idx ∘ i)).1)
#print axioms entry77ModelPrice
end Q484.Katz
