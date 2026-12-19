import Q484.Crystal.ExceptionNeroGateDoubleFlat
import Q484.Crystal.ExceptionNeroFlatMate

namespace Q484.Crystal.NeroFirstCopy

theorem gateDoubleSafe {I J L : Type} [Fintype I] [DecidableEq I] [Field L] [CharZero L]
    {k : ℕ} (w : J → Fin k → I × Fin 4) (Φ : J → (Fin k → Fin 2) → L)
    (bar : L ≃+* L) (hb : ∀ x, bar (bar x) = x)
    (w₀ : L) (hw : w₀^2 = -3) (hbar : bar w₀ = -w₀)
    (M : I → ℕ) (F : (I → NeroSL L) → L)
    (fixed : ∀ g, bar (F (fun i => neroMateSL bar (g i))) = F g)
    (bal : ∀ j u, Φ j u ≠ 0 → ∀ i, (∑ t, if (w j t).1 = i then
      (if u t = 0 then (1 : ℤ) else -1) else 0) = 0) :
    let B := fun (g : I → NeroSL L) (l : I × Fin 4) =>
      neroModeMatrix (neroConcreteNormalize (neroConcreteP w₀))
        (neroConcreteNormalize (neroConcreteQ w₀)) l.2 * (g l.1).val
    let Ψ := fun j => neroFlatMate bar (Φ j)
    (∀ j r, (fun g => neroGateFlatRead (w j) (Φ j) (B g) r) ∈ neroGateSpan M F) →
    (∀ P ∈ neroEvenProducts L M, F * P ∈ Submodule.span L (Set.range (flatFamily w Φ B))) →
    (∀ p r, (fun g => neroGateFlatRead (doubleWord w p) (doubleRow w₀ Φ Ψ p)
      (B g) r) ∈ neroGateSpan M F) ∧
    (∀ P ∈ neroEvenProducts L M, F * P ∈ Submodule.span L
      (Set.range (flatFamily (doubleWord w) (doubleRow w₀ Φ Ψ) B))) := by
  intro B Ψ safe cover
  have wn : w₀ ≠ 0 := by
    intro h
    rw [h] at hw
    norm_num at hw
  constructor
  · refine doubleFlatMem w w₀ Φ Ψ B _ safe ?_
    intro j r
    have eq : (fun g : I → NeroSL L => bar (neroGateFlatRead (w j) (Φ j)
        (B (fun i => neroMateSL bar (g i))) r)) =
        (fun g => neroGateFlatRead (w j) (Ψ j) (B g) r) :=
      funext fun g => exceptionNeroFlatMate (w j) bar (Φ j) (bal j) hb w₀ hw hbar g r
    rw [← eq]
    exact exceptionNeroGateMate bar hb M F fixed _ (safe j r)
  · intro P hP
    rw [← doubleFlatSpan w w₀ Φ Ψ B wn]
    exact (Submodule.span_mono (Set.subset_union_left :
      Set.range (flatFamily w Φ B) ⊆ Set.range (flatFamily w Φ B) ∪
        Set.range (flatFamily w Ψ B))) (cover P hP)

#print axioms gateDoubleSafe
end Q484.Crystal.NeroFirstCopy
