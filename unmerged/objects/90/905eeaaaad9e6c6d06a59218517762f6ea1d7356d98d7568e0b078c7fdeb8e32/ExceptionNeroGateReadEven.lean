import Q484.Crystal.ExceptionNeroGateReadCols
import Q484.Crystal.ExceptionNeroGateTableEven

namespace Q484.Crystal.NeroFirstCopy
open scoped Classical
variable {I J L : Type} [Field L] [Fintype I] [Fintype J] [DecidableEq J] {k : ℕ}
    (w : J → Fin k → I × Fin 4) (Φ : J → (Fin k → Fin 2) → L)
    (B : Fin 4 → Matrix (Fin 2) (Fin 2) L)

theorem gateRead_table_even (M : I → ℕ) (F : (I → NeroSL L) → L)
    (safe : ∀ i, gateRead w Φ B (Pi.single i 1) ∈ neroGateSpan M F)
    (cover : ∀ P ∈ neroEvenProducts L M, F * P ∈ LinearMap.range (gateRead w Φ B)) :
    ∃ (D : Type) (_ : Fintype D) (V : D → J × (Fin k → Fin 2) → L),
      (∃ j, gateRead w Φ B (V j) = F) ∧
      (∀ j, ∃ P ∈ neroEvenProducts L M, gateRead w Φ B (V j) = F * P) ∧
      ∀ W : Submodule L (J × (Fin k → Fin 2) → L), (∀ j, V j ∈ W) →
        (∀ g : I → NeroSL L, ∀ x, x ∈ W → firstAct w (fun i => (g i).val) x ∈ W) →
        ∀ i, Pi.single i 1 ∈ W := by
  have base : ∃ x, gateRead w Φ B x = F := by
    change F ∈ LinearMap.range (gateRead w Φ B)
    simpa only [mul_one] using cover 1 (exceptionNeroGateUnit M)
  have aux (D : Type) [Fintype D] [DecidableEq D] (T : (D → L) →ₗ[L] ((I → NeroSL L) → L))
      (act : (I → NeroSL L) → (D → L) → (D → L))
      (equiv : ∀ g x, T (act g x) = neroRightTranslate g (T x))
      (hs : ∀ i, T (Pi.single i 1) ∈ neroGateSpan M F)
      (hc : ∀ P ∈ neroEvenProducts L M, F * P ∈ LinearMap.range T)
      (hb : ∃ x, T x = F) :
      ∃ (E : Type) (_ : Fintype E) (V : E → D → L),
        (∃ j, T (V j) = F) ∧ (∀ j, ∃ P ∈ neroEvenProducts L M, T (V j) = F * P) ∧
        ∀ W : Submodule L (D → L), (∀ j, V j ∈ W) →
          (∀ g x, x ∈ W → act g x ∈ W) → ∀ i, Pi.single i 1 ∈ W := by
    have h := exceptionNeroGateTableEven M F T act equiv
    have eq : (fun a b : D => Classical.propDecidable (a=b)) = (inferInstance : DecidableEq D) :=
      Subsingleton.elim _ _
    rw [eq] at h
    exact h hs hc hb
  exact aux _ (gateRead w Φ B) (fun g => firstAct w (fun i => (g i).val))
    (gateRead_shift w Φ B) safe cover base

theorem gateRead_cols_even (M : I → ℕ) (F : (I → NeroSL L) → L)
    (safe : ∀ j r, (fun g : I → NeroSL L => neroGateFlatRead (w j) (Φ j)
      (fun l => B l.2 * (g l.1).val) r) ∈ neroGateSpan M F)
    (cover : ∀ P ∈ neroEvenProducts L M, F * P ∈ Submodule.span L
      (Set.range fun i : J × (Fin k → Fin 2) => fun g : I → NeroSL L =>
        neroGateFlatRead (w i.1) (Φ i.1) (fun l => B l.2 * (g l.1).val) i.2)) :
    ∃ (D : Type) (_ : Fintype D) (V : D → J × (Fin k → Fin 2) → L),
      (∃ j, gateRead w Φ B (V j) = F) ∧
      (∀ j, ∃ P ∈ neroEvenProducts L M, gateRead w Φ B (V j) = F * P) ∧
      ∀ W : Submodule L (J × (Fin k → Fin 2) → L), (∀ j, V j ∈ W) →
        (∀ g : I → NeroSL L, ∀ x, x ∈ W → firstAct w (fun i => (g i).val) x ∈ W) →
        ∀ i, Pi.single i 1 ∈ W := by
  apply gateRead_table_even w Φ B M F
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

