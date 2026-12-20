import Q484.HeightFull.ChosenBasisChange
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


theorem chosenGeneratorAllGrid {A : Type} [AddCommGroup A]
    {H : I ⊕ (Fin 2 ⊕ Fin 2) → Type} (E : EllipticChart H)
    (β' : killedBy N B ≃+ ZMod N × ZMod N)
    (root' : ZMod N ≃+ killedBy N (Additive Fˣ))
    (σ : F →+* ℂ)
    (hr : σ ((root' 1).val.toMul : F) = Complex.exp (2 * Real.pi * Complex.I / (N:ℂ)))
    (n : ℕ) (hn : n.Coprime N) (hpos : 0 < n) (hn' : σ (n:F) ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (hdet : U.det = 2 * Real.pi * Complex.I)
    (expE : (ℂ × ℂ) →+ A) (ι : B →+ A)
    (period : ∀ v : ℤ × ℤ, ι (β'.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val =
      expE (Ω ((v.1:ℂ)/N,(v.2:ℂ)/N)))
    (L : Type) [Field L] [IsAlgClosed L] [Algebra L ℂ]
    (P : CoordinateAut (Col I (PairIndex I)) N)
    (y : G)
    (hc : ∀ v z t, v ≠ 0 → expE (z,t) = ι v →
      E.S z ≠ 0 ∧ ∀ r : Fin 3, σ (coord v r) = ![t - E.ζ z, E.X z, E.Y z] r) :
    let perm := orbitGridPerm e P
    let D := P.trans (chosenBasisChange β β' (root.trans root'.symm))
    let w₀ := (perm y).toAdd ∘ e.symm
    let act := D.trans (chosenGridScale I n hn).symm
    let p := hpComplexCenter (orbitGridPerm e act y)
    (∀ i, chosenGeneratorBase β w₀ i ≠ 0) →
    (∀ j, σ (chosenGeneratorPoint e β coord (fun a => ((root a).val.toMul : F)) (perm y) j) =
       chosenGeneratorChart E e σ (n:F) hn' Ω U hτ p j) ∧
    ∀ i, E.S (chosenArguments e (σ (n:F)) hn' Ω U.det hτ p (chosenAxis i 0)) ≠ 0 := by
  intro perm D w₀ act p hnz
  let r := root.trans root'.symm
  let w := chosenBasisChange β β' r w₀
  have hw : D (y.toAdd ∘ e.symm) = w := by
    unfold w w₀ perm
    rw [chosenGridColumns]
    rfl
  have heq : chosenGeneratorPoint e β coord (fun a => ((root a).val.toMul : F)) (perm y) =
      chosenGeneratorPoint e β' coord (fun a => ((root' a).val.toMul : F)) (orbitGridPerm e D y) := by
    funext j
    unfold chosenGeneratorPoint
    rw [chosenGridColumns e D y,hw]
    rcases j with _ | (⟨i,k⟩|⟨j,b⟩)
    · unfold w
      rw [chosenBasisChange_split]
    · exact congrArg (fun v => coord v k) (chosenBasisChange_base β β' r w₀ i).symm
    · unfold w r
      rw [chosenBasisChange_split]
      dsimp only
      simp only [AddEquiv.trans_apply,root'.apply_symm_apply,w₀]
  rw [heq]
  refine chosenGeneratorPointGrid e β' coord (fun a => ((root' a).val.toMul : F)) E σ n hn hpos hn'
    Ω U hτ hdet expE ι period L D (orbitGridPerm e D) y id hc ?_ ?_ ?_ ?_
  · rw [chosenGridColumns]
  · intro i
    rw [chosenGridColumns,hw]
    unfold w
    rw [chosenBasisChange_base]
    exact hnz i
  · intro i
    rw [chosenGridColumns]
    rfl
  · intro j
    rw [chosenGridColumns]
    exact chosenGeneratorRoot σ root' hr L _
#print axioms chosenGeneratorAllGrid
end
end Q484.HeightGrid
