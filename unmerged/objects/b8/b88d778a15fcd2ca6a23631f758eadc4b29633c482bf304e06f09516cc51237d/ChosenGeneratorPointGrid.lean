import Q484.HeightFull.ChosenGeneratorPoint
namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height Q484.Height.MarkedProjection Q484.FourierCut
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
variable {I B F : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)] [AddCommGroup B] [Field F]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {d N : ℕ} [NeZero N] (e : Fin d ≃ Col I (PairIndex I))
    (β : killedBy N B ≃+ ZMod N × ZMod N) (coord : B → Fin 3 → F)
    (root : ZMod N → F)
local notation "G" => Multiplicative (Fin d → ZMod N)


theorem chosenGeneratorPointGrid {A : Type} [AddCommGroup A]
    {H : I ⊕ (Fin 2 ⊕ Fin 2) → Type} (E : EllipticChart H)
    (σ : F →+* ℂ) (n : ℕ) (hn : n.Coprime N) (hpos : 0 < n) (hn' : σ (n:F) ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (hdet : U.det = 2 * Real.pi * Complex.I)
    (expE : (ℂ × ℂ) →+ A) (ι : B →+ A)
    (period : ∀ v : ℤ × ℤ, ι (β.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val =
      expE (Ω ((v.1:ℂ)/N,(v.2:ℂ)/N)))
    (L : Type) [Field L] [IsAlgClosed L] [Algebra L ℂ]
    (D : CoordinateAut (Col I (PairIndex I)) N) (perm : Equiv.Perm G)
    (y : G) (g : B → B)
    (hc : ∀ v z t, v ≠ 0 → expE (z,t) = ι (g v) →
      E.S z ≠ 0 ∧ ∀ r : Fin 3, σ (coord v r) = ![t - E.ζ z, E.X z, E.Y z] r) :
    let w := D (y.toAdd ∘ e.symm)
    let w₀ := (perm y).toAdd ∘ e.symm
    let act := D.trans (chosenGridScale I n hn).symm
    let p := hpComplexCenter (orbitGridPerm e act y)
    (columnSplit I N w₀).1.1 = (columnSplit I N w).1.1 →
    (∀ i, chosenGeneratorBase β w₀ i ≠ 0) →
    (∀ i, g (chosenGeneratorBase β w₀ i) = chosenGeneratorBase β w i) →
    (∀ j, σ (root ((columnSplit I N w₀).1.2.2 j)) =
      algebraMap L ℂ (((canonicalBettiRoot L N (NeZero.ne N)).symm
        ((columnSplit I N w).1.2.2 j)).val.toMul : L)) →
    (∀ j, σ (chosenGeneratorPoint e β coord root (perm y) j) =
       chosenGeneratorChart E e σ (n:F) hn' Ω U hτ p j) ∧
    ∀ i, E.S (chosenArguments e (σ (n:F)) hn' Ω U.det hτ p (chosenAxis i 0)) ≠ 0 := by
  intro w w₀ act p hs hnz hb hr
  let f := chosenGeneratorForms (H:=H) e σ (n:F) hn' Ω U hτ
  have h := chosenGeneratorSamples (H:=H) e σ (n:F) hn' Ω U hτ p expE
  have he := chosenGridExpOrbit I Ω expE β ι period L e D y n hn hpos
  have he' := he
  dsimp only at h he'
  rw [← hdet] at he'
  have hnorm : (normalizedEquiv (σ (n:F)) hn').symm (p ∘ e.symm) =
      (normalizedEquiv (n:ℂ) (Nat.cast_ne_zero.mpr hpos.ne')).symm (p ∘ e.symm) := by
    congr 2
    exact map_natCast σ n
  rw [hnorm] at h
  have ht := h.trans he'
  have hi (i : I ⊕ (Fin 2 ⊕ Fin 2)) :
      expE (f.z i p,f.t i p) = ι (g (chosenGeneratorBase β w₀ i)) := by
    rw [hb]
    rcases i with i|i|i
    · exact congrFun (congrArg (fun a => a.2.1) ht) i
    · exact congrFun (congrArg (fun a => a.2.2.2) ht) (.inl i)
    · exact congrFun (congrArg (fun a => a.2.2.2) ht) (.inr i)
  refine ⟨?_,fun i => (hc _ _ _ (hnz i) (hi i)).1⟩
  rintro (_| (⟨i,r⟩|⟨j,b⟩))
  · change σ (((columnSplit I N w₀).1.1.val:F) / N) = f.x p
    rw [map_div₀,map_natCast,map_natCast,hs]
    exact (congrArg Prod.fst ht).symm
  · exact (hc _ _ _ (hnz i) (hi i)).2 r
  · have htj := congrFun (congrArg (fun a => a.2.2.1) ht) j
    have hposj := (hr j).trans htj.symm
    cases b
    · change σ ((root ((columnSplit I N w₀).1.2.2 j))⁻¹) =
        Complex.exp (-(chosenArguments e (σ (n:F)) hn' Ω U.det hτ p (.center j)))
      rw [map_inv₀, Complex.exp_neg,hposj]
      rfl
    · exact hposj
#print axioms chosenGeneratorPointGrid
end
end Q484.HeightGrid
