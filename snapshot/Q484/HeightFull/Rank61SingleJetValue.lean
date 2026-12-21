import Q484.HeightFull.Rank61SingleJetMap

namespace Q484.HeightGrid
open Q484.Mixed Q484.Crystal Q484.Height Q484.FourierCut MvPolynomial Filter Topology
open Q484.ChartPhysical Q484.Arch Q484.CompareFull Q484.Smooth Q484.Readout Q484.Main
open Q484.Signed Q484.Local Q484.TraceNext Q484.Quant Q484.TraceFull Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open Q484.Height.MarkedProjection Matrix
open scoped Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

theorem rank61SingleJetValue {F I J : Type} [Field F] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    {K : I ⊕ (Fin 2 ⊕ Fin 2) → Type} [∀ i, IsEmpty (K i)]
    {d D : ℕ} (f : Fin D ≃ Col I J) (e : Fin d ≃ SingleCol I J) (row col : J → I)
    (E : EllipticChart K) (n g₂ : F) (τ : F →+* ℂ) (hn : τ n ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (hg : τ g₂ = E.g₂) (x : MarkParam I J → F) (p : Fin d → ℂ)
    (point : ChosenGenerator I J → F) (q : MvPolynomial (ChosenGenerator I J) F) :
    let π := e.symm ∘ collapseCol ∘ f
    let b := chosenGeneratorChart E f τ n hn Ω U hτ
    let B := markedIncrementMatrix row col (τ ∘ x) (τ n) hn Ω U hτ
    let v := symbolDirections ((2 * Real.pi * Complex.I : ℂ) • ((singleMatrix B).submatrix e e)ᵀ)
    let W := fun (i : Fin D) (j : ChosenGenerator I J) =>
      ∑ s, C (shearMatrix row col x s (f i)) * chosenGeneratorField n g₂ s j
    (∀ i, E.S (chosenArguments f (τ n) hn Ω U.det hτ (p ∘ π) (chosenAxis i 0)) ≠ 0) →
    (∀ j, τ (point j) = b (p ∘ π) j) →
    ∀ k : Fin d → ℕ,
      τ (eval point (mixedJetPoly (rank61SingleFields π W) (fun _ : Unit => q) () k)) =
      holoMultiDeriv v k (fun y => eval (b (y ∘ π)) (MvPolynomial.map τ q)) p /
        (∏ j, ((k j).factorial : ℂ)) := by
  intro π b B v W hs hp k
  have he : τ.comp (eval point) = (eval (b (p ∘ π))).comp (MvPolynomial.map τ) := by
    ext i <;> simp [hp]
  have ha := rank61SingleAnalytic f E τ n hn Ω U hτ (p ∘ π) hs
  have hd := rank61SingleODE f e row col E n g₂ τ hn Ω U hτ hg (τ ∘ x) p
    (MvPolynomial.map τ q) (∑ i, k i) hs ha k le_rfl
  rw [← RingHom.comp_apply, he, RingHom.comp_apply]
  unfold W π
  rw [rank61SingleJetMap f e row col n g₂ τ x q k]
  exact hd.symm

#print axioms rank61SingleJetValue
end Q484.HeightGrid
