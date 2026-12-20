import Q484.HeightFull.ChosenGeneratorFrames
import Q484.HeightFull.Rank61SingleRow
import Q484.HeightFull.ChosenPsiRow
import Q484.HeightFull.ChosenPsiHoloShear
import Q484.HeightFull.ChosenGeneratorODE
namespace Q484.HeightGrid
open Q484.Mixed Q484.Crystal Q484.Height Q484.FourierCut MvPolynomial Filter Topology
open Q484.ChartPhysical Q484.Arch Q484.CompareFull Q484.Smooth Q484.Readout Q484.Main
open Q484.Signed Q484.Local Q484.TraceNext Q484.Quant Q484.TraceFull Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency true

open Q484.Height.MarkedProjection Matrix
theorem rank61SingleODE {F I J B₀ : Type} {K : B₀ → Type} [Field F] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    {d D : ℕ} (f : Fin D ≃ Col I J) (e : Fin d ≃ SingleCol I J) (row col : J → I)
    (E : EllipticChart K) (n g₂ : F) (τ : F →+* ℂ) (hn : τ n ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (hg : τ g₂ = E.g₂) (z : MarkParam I J → ℂ) (p : Fin d → ℂ)
    (q : MvPolynomial (ChosenGenerator I J) ℂ) (order : ℕ) :
    let π := e.symm ∘ collapseCol ∘ f
    let b := chosenGeneratorChart E f τ n hn Ω U hτ
    let B := markedIncrementMatrix row col z (τ n) hn Ω U hτ
    let v := symbolDirections ((2 * Real.pi * Complex.I : ℂ) • ((singleMatrix B).submatrix e e)ᵀ)
    let W := fun (i : Fin D) (j : ChosenGenerator I J) =>
      ∑ s, C (shearMatrix row col z s (f i)) * MvPolynomial.map τ (chosenGeneratorField n g₂ s j)
    (∀ i, E.S (chosenArguments f (τ n) hn Ω U.det hτ (p ∘ π) (chosenAxis i 0)) ≠ 0) →
    (∀ j, AnalyticAt ℂ (fun y => b y j) (p ∘ π)) →
    ∀ k : Fin d → ℕ, (∑ i, k i) ≤ order →
      holoMultiDeriv v k (fun y => eval (b (y ∘ π)) q) p / (∏ j, ((k j).factorial : ℂ)) =
      eval (b (p ∘ π)) (mixedJetPoly (rank61SingleFields π W) (fun _ : Unit => q) () k) := by
  intro π b B v W hs ha k hk
  let M := (2 * Real.pi * Complex.I : ℂ) • (B.submatrix f f)ᵀ
  let A := (2 * Real.pi * Complex.I : ℂ) • ((singleMatrix B).submatrix e e)ᵀ
  have keep (w : Fin d → ℂ) : M.transpose.mulVec (w ∘ π) = (A.transpose.mulVec w) ∘ π := by
    unfold M A
    rw [Matrix.transpose_smul, Matrix.transpose_smul, Matrix.smul_mulVec, Matrix.smul_mulVec,
      rank61SingleRowKeep f e row col z (τ n) hn Ω U hτ w]
    rfl
  have hid (a : MvPolynomial (ChosenGenerator I J) ℂ) : MvPolynomial.map (RingHom.id ℂ) a = a := by
    induction a using MvPolynomial.induction_on with
    | C => simp
    | add _ _ h g => simp [h,g]
    | mul_X _ _ h => simp [h]
  have hd : ∀ (w : Fin D → ℂ) j, ∀ᶠ t in 𝓝 (0 : ℂ),
      HasDerivAt (fun a : ℂ => b (p ∘ π + ∑ i, (a • w) i • symbolDirections M i) j)
        (∑ i, w i * eval (b (p ∘ π + ∑ l, (t • w) l • symbolDirections M l))
          (MvPolynomial.map (RingHom.id ℂ) (W i j))) t := by
    intro w j
    filter_upwards [chosenGeneratorODE E f row col z τ n g₂ hn Ω U hτ (p ∘ π) hg hs w j] with t ht
    simp only [hid,W,map_sum,map_mul,eval_C]
    rw [chosenShearDerivativeSum f row col z w
      (fun s => eval (b (p ∘ π + ∑ l, (t • w) l • symbolDirections M l))
        (MvPolynomial.map τ (chosenGeneratorField n g₂ s j)))]
    exact ht
  simpa only [hid] using
    rank61SingleRow π M A keep (RingHom.id ℂ) W (fun _ : Unit => q) b p ha hd () order k hk
#print axioms rank61SingleODE
theorem rank61SingleAnalytic {F I J : Type} [Field F] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    {K : I ⊕ (Fin 2 ⊕ Fin 2) → Type} [∀ i, IsEmpty (K i)]
    {D : ℕ} (f : Fin D ≃ Col I J) (E : EllipticChart K)
    (τ : F →+* ℂ) (n : F) (hn : τ n ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (p : Fin D → ℂ)
    (hs : ∀ i, E.S (chosenArguments f (τ n) hn Ω U.det hτ p (chosenAxis i 0)) ≠ 0) :
    ∀ j, AnalyticAt ℂ (fun y => chosenGeneratorChart E f τ n hn Ω U hτ y j) p := by
  rw [chosenGeneratorChart_eq]
  let A : FrameForms K D := chosenGeneratorForms f τ n hn Ω U hτ
  have safe : A.safe E p := ⟨hs, fun _ j => isEmptyElim j, fun _ j => isEmptyElim j⟩
  rintro (_ | (t | ⟨j,b⟩))
  · exact A.analytic E p safe ((),some (.inl ()))
  · exact A.analytic E p safe ((),some (.inr (.inl t)))
  · let γ := chosenGeneratorGamma f τ n hn Ω U hτ j b
    let g : (Fin D → ℂ) →L[ℂ] ℂ := ⟨γ,γ.continuous_of_finiteDimensional⟩
    exact (g.analyticAt p).cexp
#print axioms rank61SingleAnalytic
end Q484.HeightGrid

