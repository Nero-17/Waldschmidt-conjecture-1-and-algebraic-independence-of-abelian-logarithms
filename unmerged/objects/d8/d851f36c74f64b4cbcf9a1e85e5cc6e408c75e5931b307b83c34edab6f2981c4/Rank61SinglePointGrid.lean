import Q484.HeightFull.ChosenGeneratorAllGrid
import Q484.HeightFull.SameCurveAugment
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


theorem rank61SinglePointGrid {A : Type} [AddCommGroup A]
    {H : I ⊕ (Fin 2 ⊕ Fin 2) → Type} (E : EllipticChart H)
    (β' : killedBy N B ≃+ ZMod N × ZMod N)
    (r : ZMod N ≃+ ZMod N)
    (σ : F →+* ℂ)

    (n : ℕ) (hn : n.Coprime N) (hpos : 0 < n) (hn' : σ (n:F) ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (hdet : U.det = 2 * Real.pi * Complex.I)
    (expE : (ℂ × ℂ) →+ A) (ι : B →+ A)
    (period : ∀ v : ℤ × ℤ, ι (β'.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val =
      expE (Ω ((v.1:ℂ)/N,(v.2:ℂ)/N)))
    (L : Type) [Field L] [IsAlgClosed L] [Algebra L ℂ]
    {a : ℕ} (idx : Fin a ≃ SingleCol I (PairIndex I))
    (act : CoordinateAut (SingleCol I (PairIndex I)) N)
    (compat : ∀ x, act x ∘ collapseCol =
      (chosenGridScale I n hn).symm (chosenBasisChange β β' r (x ∘ collapseCol)))
    (t : Multiplicative (Fin a → ZMod N))
    (hc : ∀ v z u, v ≠ 0 → expE (z,u) = ι v →
      E.S z ≠ 0 ∧ ∀ j : Fin 3, σ (coord v j) = ![u - E.ζ z, E.X z, E.Y z] j) :
    let π := idx.symm ∘ collapseCol ∘ e
    let w := (t.toAdd ∘ idx.symm) ∘ collapseCol
    let w' := chosenBasisChange β β' r w
    (∀ i, chosenGeneratorBase β' w' i ≠ 0) →
    (∀ j, σ ((root ((columnSplit I N w).1.2.2 j)).val.toMul : F) =
      Complex.exp ((((columnSplit I N w').1.2.2 j).val : ℂ) *
        (2 * Real.pi * Complex.I / (N:ℂ)))) →
    (∀ j, σ (chosenGeneratorPoint e β coord (fun b => ((root b).val.toMul : F))
        (Multiplicative.ofAdd (t.toAdd ∘ π)) j) =
      chosenGeneratorChart E e σ (n:F) hn' Ω U hτ
        (hpComplexCenter (Multiplicative.ofAdd (act (t.toAdd ∘ idx.symm) ∘ idx)) ∘ π) j) ∧
    ∀ i, E.S (chosenArguments e (σ (n:F)) hn' Ω U.det hτ
      (hpComplexCenter (Multiplicative.ofAdd (act (t.toAdd ∘ idx.symm) ∘ idx)) ∘ π) (chosenAxis i 0)) ≠ 0 := by
  intro π w w' hnz hr
  let y : G := Multiplicative.ofAdd (t.toAdd ∘ π)
  let D := chosenBasisChange (I:=I) β β' r
  let root' := fun b => ((root (r.symm b)).val.toMul : F)
  have hw : y.toAdd ∘ e.symm = w := by
    funext i
    simp [y,π,w,Function.comp_apply]
  have hw' : (orbitGridPerm e D y).toAdd ∘ e.symm = w' := by
    rw [chosenGridColumns,hw]
  have heq : chosenGeneratorPoint e β coord (fun b => ((root b).val.toMul : F)) y =
      chosenGeneratorPoint e β' coord root' (orbitGridPerm e D y) := by
    funext j
    unfold chosenGeneratorPoint
    rw [hw',hw]
    rcases j with _ | (⟨i,k⟩|⟨j,b⟩)
    · unfold w'
      rw [chosenBasisChange_split]
    · exact congrArg (fun v => coord v k) (chosenBasisChange_base β β' r w i).symm
    · unfold w' root'
      rw [chosenBasisChange_split]
      simp only [AddEquiv.symm_apply_apply]
  have hp : hpComplexCenter (orbitGridPerm e (D.trans (chosenGridScale I n hn).symm) y) =
      hpComplexCenter (Multiplicative.ofAdd (act (t.toAdd ∘ idx.symm) ∘ idx)) ∘ π := by
    have eq : (orbitGridPerm e (D.trans (chosenGridScale I n hn).symm) y).toAdd =
        (act (t.toAdd ∘ idx.symm) ∘ idx) ∘ π := by
      change ((chosenGridScale I n hn).symm (D (y.toAdd ∘ e.symm))) ∘ e = _
      rw [hw]
      change ((chosenGridScale I n hn).symm (chosenBasisChange β β' r
        ((t.toAdd ∘ idx.symm) ∘ collapseCol))) ∘ e = _
      rw [← compat]
      funext i
      simp [π,Function.comp_apply]
    rw [show orbitGridPerm e (D.trans (chosenGridScale I n hn).symm) y =
      Multiplicative.ofAdd ((act (t.toAdd ∘ idx.symm) ∘ idx) ∘ π) from
        congrArg Multiplicative.ofAdd eq]
    rfl
  have h := chosenGeneratorPointGrid e β' coord root' E σ n hn hpos hn'
    Ω U hτ hdet expE ι period L D (orbitGridPerm e D) y id hc
  dsimp only at h
  rw [chosenGridColumns,hw] at h
  have hz : ∀ j, σ (root' ((columnSplit I N w').1.2.2 j)) =
      algebraMap L ℂ (((canonicalBettiRoot L N (NeZero.ne N)).symm
        ((columnSplit I N w').1.2.2 j)).val.toMul : L) := by
    intro j
    rw [orbit_root_coordinate]

    have hj := hr j
    unfold root' w'
    rw [chosenBasisChange_split]
    simp only [AddEquiv.symm_apply_apply]
    simpa only [w',chosenBasisChange_split] using hj
  rw [← hp,heq]
  exact h rfl hnz (fun _ => rfl) hz
#print axioms rank61SinglePointGrid
end
end Q484.HeightGrid