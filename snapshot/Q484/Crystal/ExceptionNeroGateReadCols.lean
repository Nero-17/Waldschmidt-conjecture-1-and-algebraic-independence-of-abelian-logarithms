import Q484.Crystal.ExceptionNeroGateRead
import Q484.Crystal.ExceptionNeroGateFlat

namespace Q484.Crystal.NeroFirstCopy
open scoped Classical
variable {I J L : Type} [Field L] [Fintype I] [Fintype J] [DecidableEq J] {k : ℕ}
    (w : J → Fin k → I × Fin 4) (Φ : J → (Fin k → Fin 2) → L)
    (B : Fin 4 → Matrix (Fin 2) (Fin 2) L)

theorem gateRead_col (j : J) (r : Fin k → Fin 2) :
    gateRead w Φ B (Pi.single (j,r) 1) =
      fun g : I → NeroSL L => neroGateFlatRead (w j) (Φ j)
        (fun l => B l.2 * (g l.1).val) r := by
  funext g
  simp only [gateRead, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun a _ => ?_
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, localTensor]
  · intro i _ hi
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, hi]
  · simp

theorem gateRead_cols (M : I → ℕ) (F : (I → NeroSL L) → L)
    (safe : ∀ j r, (fun g : I → NeroSL L => neroGateFlatRead (w j) (Φ j)
      (fun l => B l.2 * (g l.1).val) r) ∈ neroGateSpan M F)
    (cover : ∀ P ∈ neroEvenProducts L M, F * P ∈ Submodule.span L
      (Set.range fun i : J × (Fin k → Fin 2) => fun g : I → NeroSL L =>
        neroGateFlatRead (w i.1) (Φ i.1) (fun l => B l.2 * (g l.1).val) i.2)) :
    ∃ (D : Type) (_ : Fintype D) (V : D → J × (Fin k → Fin 2) → L),
      (∃ j, gateRead w Φ B (V j) = F) ∧
      (∀ j, ∃ P, gateRead w Φ B (V j) = F * P) ∧
      ∀ W : Submodule L (J × (Fin k → Fin 2) → L), (∀ j, V j ∈ W) →
        (∀ g : I → NeroSL L, ∀ x, x ∈ W → firstAct w (fun i => (g i).val) x ∈ W) →
        ∀ i, Pi.single i 1 ∈ W := by
  apply gateRead_table w Φ B M F
  · rintro ⟨j,r⟩
    rw [gateRead_col]
    exact safe j r
  · intro P hP
    refine (Submodule.span_le.mpr ?_ : Submodule.span L
      (Set.range fun i : J × (Fin k → Fin 2) => fun g : I → NeroSL L =>
        neroGateFlatRead (w i.1) (Φ i.1) (fun l => B l.2 * (g l.1).val) i.2) ≤
          LinearMap.range (gateRead w Φ B)) (cover P hP)
    rintro _ ⟨⟨j,r⟩,rfl⟩
    exact ⟨Pi.single (j,r) 1, gateRead_col w Φ B j r⟩

end Q484.Crystal.NeroFirstCopy
