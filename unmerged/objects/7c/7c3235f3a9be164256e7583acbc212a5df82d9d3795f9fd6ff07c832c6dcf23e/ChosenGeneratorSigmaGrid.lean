import Q484.HeightFull.ChosenRootAction
namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height Q484.Height.MarkedProjection Q484.FourierCut
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
variable {I B F : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)] [AddCommGroup B] [Field F]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {d N : ℕ} [NeZero N] (e : Fin d ≃ Col I (PairIndex I))
    (β : killedBy N B ≃+ ZMod N × ZMod N) (coord : B → Fin 3 → F)
    (root : ZMod N ≃+ killedBy N (Additive Fˣ))
local notation "G" => Multiplicative (Fin d → ZMod N)


theorem chosenGeneratorSigmaGrid {A : Type} [AddCommGroup A]
    {H : I ⊕ (Fin 2 ⊕ Fin 2) → Type} (E : EllipticChart H)
    {K : Type} [Field K] [Algebra K F] [DistribMulAction (F ≃ₐ[K] F) B]
    (σ τ : F →+* ℂ) (g : F ≃ₐ[K] F) (he : ∀ a, σ a = τ (g a))
    (hr : τ ((root 1).val.toMul : F) = Complex.exp (2 * Real.pi * Complex.I / (N:ℂ)))
    (n : ℕ) (hn : n.Coprime N) (hpos : 0 < n) (hn' : σ (n:F) ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (hdet : U.det = 2 * Real.pi * Complex.I)
    (expE : (ℂ × ℂ) →+ A) (ι : B →+ A)
    (period : ∀ v : ℤ × ℤ, ι (β.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val =
      expE (Ω ((v.1:ℂ)/N,(v.2:ℂ)/N)))
    (L : Type) [Field L] [IsAlgClosed L] [Algebra L ℂ]
    (P : CoordinateAut (Col I (PairIndex I)) N)
    (y : G)
    (hc : ∀ v z t, v ≠ 0 → expE (z,t) = ι (g • v) →
      E.S z ≠ 0 ∧ ∀ r : Fin 3, σ (coord v r) = ![t - E.ζ z, E.X z, E.Y z] r) :
    let perm := orbitGridPerm e P
    let D := P.trans (chosenPureAction β g (chosenRootAction root g))
    let w₀ := (perm y).toAdd ∘ e.symm
    let act := D.trans (chosenGridScale I n hn).symm
    let p := hpComplexCenter (orbitGridPerm e act y)
    (∀ i, chosenGeneratorBase β w₀ i ≠ 0) →
    (∀ j, σ (chosenGeneratorPoint e β coord (fun a => ((root a).val.toMul : F)) (perm y) j) =
       chosenGeneratorChart E e σ (n:F) hn' Ω U hτ p j) ∧
    ∀ i, E.S (chosenArguments e (σ (n:F)) hn' Ω U.det hτ p (chosenAxis i 0)) ≠ 0 := by
  intro perm D w₀ act p hnz
  have hw : D (y.toAdd ∘ e.symm) = chosenPureAction β g (chosenRootAction root g) w₀ := by
    unfold w₀ perm
    rw [chosenGridColumns]
    rfl
  refine chosenGeneratorPointGrid e β coord (fun a => ((root a).val.toMul : F)) E σ n hn hpos hn'
    Ω U hτ hdet expE ι period L D perm y (fun v => g • v) hc ?_ hnz ?_ ?_
  · rw [hw,chosenPureAction_split]
  · intro i
    rw [hw]
    exact chosenPureAction_base β g (chosenRootAction root g) w₀ i
  · intro j
    rw [hw,chosenPureAction_split,he,chosenRootAction_spec]
    exact chosenGeneratorRoot τ root hr L _
#print axioms chosenGeneratorSigmaGrid
end
end Q484.HeightGrid
