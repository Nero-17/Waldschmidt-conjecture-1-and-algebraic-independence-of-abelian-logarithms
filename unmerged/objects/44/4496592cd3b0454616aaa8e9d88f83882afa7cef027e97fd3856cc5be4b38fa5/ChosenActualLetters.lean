import Q484.SignedFull.DirectTrimmedSample
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Upper Q484.Quant Q484.MovingCompare Q484.General
open Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Matrix MvPolynomial
open Q484.Height Q484.Crystal Q484.Readout Q484.CompareFull Q484.Division
open Q484.Local Q484.Mixed NumberField IsDedekindDomain
open scoped NumberField Classical
set_option maxHeartbeats 18000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
set_option Elab.async false

theorem chosen_actual_letters {F Base S I₀ J₀ Y W : Type} [Field F] [NumberField F]
    [Field Base] [NumberField Base] [Algebra Base F] [IsScalarTower ℚ Base F]
    [Fintype Y] [DecidableEq Y] [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)]
    (row col : J₀ → I₀)
    (r : ℕ) (marks : MarkIndex I₀ J₀ → ℤ)
    {length s : ℕ} (H₀ N : ℕ) (radius : ℝ) (digits : Fin (length*s) × Bool → ℤ → List S)
    (K : W → Type) [∀ v, NormedField (K v)] [∀ v, IsUltrametricDist (K v)] (σ : ∀ v, F →+* K v)
    (x : ∀ v, MarkParam I₀ J₀ → K v)
    (op : W → S → Matrix Y Y (MvPolynomial (MarkParam I₀ J₀) F)) (raw : S → Matrix Y Y F)
    (M P : ℝ) (hM : 0 ≤ M) (hP : 0 ≤ P)
    (pair : ∀ v u i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*P)) (σ v (raw u i j))
      (eval (x v) (MvPolynomial.map (σ v) (op v u i j)))) :
    TrimmedSample (Base := Base) row col r marks H₀ N radius digits K σ x op raw 1
      (fun _ => waveShear (Equiv.refl Y) (1 : Matrix Y Y F)) (fun _ _ => 0) 0 1 1 M P := by
  have hs : waveShear (Equiv.refl Y) (1 : Matrix Y Y F) = 1 := by
    ext i j
    rfl
  rw [hs]
  refine trimmed_sample_of_pair (Base := Base) row col r marks H₀ N radius digits K σ x op raw 1 (fun _ => 1) (fun _ _ => 0) 0 1 1 M P hM hP ?_ ?_ ?_
  · intro v u i j
    exact ⟨0, by simp⟩
  · intro v u
    simp
  · intro v u i j
    have oneC : (1 : Matrix Y Y F).map (C : F →+* MvPolynomial (MarkParam I₀ J₀) F) = 1 := by ext i j; simp [Matrix.one_apply]; split <;> simp
    have zeroC : (0 : Matrix Y Y F).map (C : F →+* MvPolynomial (MarkParam I₀ J₀) F) = 0 := by ext; simp
    simp only [oneC,zeroC,add_zero,mul_one]
    exact pair v u i j

#print axioms chosen_actual_letters
end Q484.Signed.Direct


