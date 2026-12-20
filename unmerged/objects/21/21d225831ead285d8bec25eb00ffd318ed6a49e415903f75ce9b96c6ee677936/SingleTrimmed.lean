import Q484.SignedFull.SinglePair
import Q484.SignedFull.TrimmedLiftedPair
import Q484.Local.WaveShear

namespace Q484.Signed
open Q484.HeightGrid Q484.Crystal Q484.Tensor Q484.Readout Q484.Local MvPolynomial
open Q484.Criterion Q484.Height Q484.MovingCompare Q484.Spectral
open scoped Classical
set_option maxHeartbeats 14000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
set_option Elab.async false
theorem identity_trimmed_word {F S V I₀ J₀ Y W : Type} [Field F] [NumberField F]
    [Fintype Y] [DecidableEq Y] [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)]
    (row col : J₀ → I₀) (scale : ℕ) (idx : V → Option (MarkIndex I₀ J₀))
    (r : ℕ)
    {length s : ℕ} (H₀ N : ℕ) (radius : ℝ) (digits : Fin (length*s) × Bool → ℤ → List S)
    (K : W → Type) [∀ v, NormedField (K v)] [∀ v, CharZero (K v)] [∀ v, IsUltrametricDist (K v)] (σ : ∀ v, F →+* K v)
    (x : ∀ v, MarkParam I₀ J₀ → K v)
    (op : W → S → Matrix Y Y (MvPolynomial V F)) (raw : S → Matrix Y Y F)
    (M P : ℝ) (hM : 0 ≤ M)
    (pair : ∀ v u i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*P)) (σ v (raw u i j))
      (eval (x v) (MvPolynomial.map (σ v) (chartSubstitution row col scale idx (op v u i j))))) :
    TrimmedWordSample row col scale idx r H₀ N radius digits K σ x op raw
      1 (fun _ => 1) (fun _ _ => 0) M P := by
  refine trimmed_word_of_pair row col scale idx r H₀ N radius digits K σ x op raw
    1 (fun _ => 1) (fun _ _ => 0) M P hM ?_
  intro v u i j repl
  have h1 : (1 : Matrix Y Y F).map (C : F →+* MvPolynomial V F) = 1 := by
    ext a b : 1
    simp [Matrix.one_apply]
  have h0 : (0 : Matrix Y Y F).map (C : F →+* MvPolynomial V F) = 0 := by
    ext a b : 1
    simp
  have he : repl = op v u := by
    unfold repl
    rw [h1, h0, mul_one, add_zero]
  rw [he, mul_one]
  exact pair v u i j

theorem identity_trimmed_sample {F Base S V I₀ J₀ Y W : Type} [Field F] [NumberField F]
    [Field Base] [NumberField Base] [Algebra Base F] [IsScalarTower ℚ Base F]
    [Fintype Y] [DecidableEq Y] [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)]
    (row col : J₀ → I₀) (scale : ℕ) (idx : V → Option (MarkIndex I₀ J₀))
    (r : ℕ) (marks : MarkIndex I₀ J₀ → ℤ)
    {length s : ℕ} (H₀ N : ℕ) (radius : ℝ) (digits : Fin (length*s) × Bool → ℤ → List S)
    (K : W → Type) [∀ v, NormedField (K v)] [∀ v, IsUltrametricDist (K v)] (σ : ∀ v, F →+* K v)
    (x : ∀ v, MarkParam I₀ J₀ → K v)
    (op : W → S → Matrix Y Y (MvPolynomial V F)) (raw : S → Matrix Y Y F)
    (M P : ℝ) (hM : 0 ≤ M) (hP : 0 ≤ P)
    (pair : ∀ v u i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*P)) (σ v (raw u i j))
      (eval (x v) (MvPolynomial.map (σ v) (chartSubstitution row col scale idx (op v u i j))))) :
    TrimmedSample (Base := Base) row col scale idx r marks H₀ N radius digits
      K σ x op raw 1 (fun _ => waveShear (Equiv.refl Y) (1 : Matrix Y Y F)) (fun _ _ => 0) 0 1 1 M P := by
  refine trimmed_sample_of_pair (Base := Base) row col scale idx r marks H₀ N radius digits
    K σ x op raw 1 (fun _ => 1) (fun _ _ => 0) 0 1 1 M P hM hP ?_ ?_ ?_
  · intro v u i j
    exact ⟨0, by simp⟩
  · intro v u
    simp
  intro v u i j repl
  have h1 : (1 : Matrix Y Y F).map (C : F →+* MvPolynomial V F) = 1 := by
    ext a b : 1
    simp [Matrix.one_apply]
  have h0 : (0 : Matrix Y Y F).map (C : F →+* MvPolynomial V F) = 0 := by
    ext a b : 1
    simp
  have he : repl = op v u := by
    unfold repl
    rw [h1, h0, mul_one, add_zero]
  rw [he, mul_one]
  exact pair v u i j

#print axioms identity_trimmed_sample

theorem identity_trim_ranks {Y F : Type} [Fintype Y] [DecidableEq Y] [Field F] :
    (0 : Matrix Y Y F).rank ≤ 0 + (1 - (1 : Matrix Y Y F)).rank +
      (1 - waveShear (1 : Equiv.Perm Y) (1 : Matrix Y Y F)).rank := by
  simp

#print axioms identity_trimmed_word
end Q484.Signed

namespace Q484.CompareFull
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext
open Q484.HeightGrid Q484.Crystal Q484.Signed Q484.Height Q484.Tensor Q484.Local
open Q484.Criterion Q484.Readout Q484.MovingCompare Q484.Spectral
open scoped Classical
set_option maxHeartbeats 18000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
set_option Elab.async false

theorem singleTrimmed {k d N : ℕ} [NeZero N] {β G K Vars W : Type} [Fintype β] [DecidableEq β]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (m J J₀ : ℕ)
    (left : W → (Fin k × β) → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial Vars K))
    (w : W → (Fin k → Fin d) → MvPolynomial Vars K)
    (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K) (q : (Fin k × β) → G → Fin d → ZMod N)
    (left₀ : (Fin k × β) → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (h₀ : (Fin k → Fin d) → K)
    (F : W → Type) [∀ v, NormedField (F v)] [∀ v, CharZero (F v)] [∀ v, IsUltrametricDist (F v)]
    (embed : ∀ v, K →+* F v) {I₁ J₁ : Type}
    [Fintype I₁] [DecidableEq I₁] [Fintype J₁] [DecidableEq J₁]
    [Fintype (Col I₁ J₁)] [DecidableEq (Col I₁ J₁)]
    (row col : J₁ → I₁) (scale : ℕ) (idx : Vars → Option (MarkIndex I₁ J₁))
    (point : ∀ v, MarkParam I₁ J₁ → F v)
    (r : ℕ) {length s : ℕ} (H₀ N₁ : ℕ) (radius : ℝ)
    (digits : Fin (length*s) × Bool → ℤ → List (SingleAlphabet (Fin k × β) d m))
    (M prec : ℝ) (hM : 0 ≤ M)
    (hleft : ∀ v a u i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*prec)) (embed v (left₀ a u i j))
      (MvPolynomial.eval (point v) (MvPolynomial.map (embed v) (chartSubstitution row col scale idx (left v a u i j)))))
    (hw : ∀ v i, MvPolynomial.eval (point v) (MvPolynomial.map (embed v)
      (chartSubstitution row col scale idx (w v i))) = embed v (h₀ i))
    (hright : ∀ v t a b, ‖embed v (jetRight χ q full J J₀ (movingDirection β h₀) ζ P m t a b)‖ ≤ (2:ℝ)^M) :
    TrimmedWordSample row col scale idx r H₀ N₁ radius digits F embed point
      (fun v l => waveShear 1 (modelReplacement P full m J J₀ (left v) (w v) χ ζ q l))
      (singleLetters (RetainedBox full m J) (Subtype P) left₀
        (jetRight χ q full J J₀ (movingDirection β h₀) ζ P m))
      1 (fun _ => 1) (fun _ _ => 0) M prec := by
  refine identity_trimmed_word row col scale idx r H₀ N₁ radius digits F embed point
    _ _ M prec hM ?_
  intro v l a b
  exact singleChartPair P full m J J₀ (left v) (w v) χ ζ q left₀ h₀ (embed v)
    row col scale idx (point v) (by positivity) (by positivity) (hleft v) (hw v) (hright v) l a b

#print axioms singleTrimmed
end Q484.CompareFull


