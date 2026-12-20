import Q484.SignedFull.SingleTrimmed

namespace Q484.CompareFull
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext
open Q484.HeightGrid Q484.Crystal Q484.Signed Q484.Height Q484.Tensor Q484.Local
open Q484.Criterion Q484.Readout Q484.MovingCompare Q484.Spectral
open scoped Classical
set_option maxHeartbeats 18000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
set_option Elab.async false

theorem singleTrimmedSample {k d N : ℕ} [NeZero N] {β G K Vars W Base : Type} [Fintype β] [DecidableEq β]
    [Field K] [NumberField K] [Field Base] [NumberField Base] [Algebra Base K] [IsScalarTower ℚ Base K] [Group G] [Fintype G] [DecidableEq G]
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (m J J₀ : ℕ)
    (left : W → (Fin k × β) → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial Vars K))
    (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K) (q : (Fin k × β) → G → Fin d → ZMod N)
    (left₀ : (Fin k × β) → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (h₀ : (Fin k → Fin d) → K)
    (F : W → Type) [∀ v, NormedField (F v)] [∀ v, IsUltrametricDist (F v)]
    (embed : ∀ v, K →+* F v) {I₁ J₁ : Type}
    [Fintype I₁] [DecidableEq I₁] [Fintype J₁] [DecidableEq J₁]
    [Fintype (Col I₁ J₁)] [DecidableEq (Col I₁ J₁)]
    (row col : J₁ → I₁) (scale : ℕ) (idx : Vars → Option (MarkIndex I₁ J₁))
    (point : ∀ v, MarkParam I₁ J₁ → F v)
    (r : ℕ) (marks : MarkIndex I₁ J₁ → ℤ) {length s : ℕ} (H₀ N₁ : ℕ) (radius : ℝ)
    (digits : Fin (length*s) × Bool → ℤ → List (SingleAlphabet (Fin k × β) d m))
    (M prec : ℝ) (hM : 0 ≤ M) (hprec : 0 ≤ prec)
    (hleft : ∀ v a u i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*prec)) (embed v (left₀ a u i j))
      (MvPolynomial.eval (point v) (MvPolynomial.map (embed v) (chartSubstitution row col scale idx (left v a u i j)))))
    (hright : ∀ v t a b, ‖embed v (jetRight χ q full J J₀ (movingDirection β h₀) ζ P m t a b)‖ ≤ (2:ℝ)^M) :
    TrimmedSample (Base := Base) row col scale idx r marks H₀ N₁ radius digits F embed point
      (fun v => modelReplacement P full m J J₀ (left v) (fun i => MvPolynomial.C (h₀ i)) χ ζ q)
      (singleLetters (RetainedBox full m J) (Subtype P) left₀
        (jetRight χ q full J J₀ (movingDirection β h₀) ζ P m))
      1 (fun _ => waveShear (Equiv.refl _) 1) (fun _ _ => 0) 0 1 1 M prec := by
  refine identity_trimmed_sample (Base := Base) row col scale idx r marks H₀ N₁ radius digits F embed point
    _ _ M prec hM hprec ?_
  intro v l a b
  refine singleChartPair P full m J J₀ (left v) (fun i => MvPolynomial.C (h₀ i)) χ ζ q left₀ h₀ (embed v)
    row col scale idx (point v) (by positivity) (by positivity) (hleft v) ?_ (hright v) l a b
  intro i
  rw [chartSubstitution_eval]
  simp

#print axioms singleTrimmedSample
end Q484.CompareFull



