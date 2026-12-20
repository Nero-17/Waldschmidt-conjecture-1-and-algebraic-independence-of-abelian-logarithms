import Q484.Crystal.ExceptionNeroFixedUniqueClosure
import Q484.Crystal.LocalShear23

namespace Q484.Crystal.NeroFirstCopy

variable {F E K : Type} [Field F] [Field E] [NormedField K]

theorem localShearClosureLE23 (f : F →+* E) (σ : F →+* K) (τ : E →+* K)
    (h : σ = τ.comp f) : fixedUniqueClosure σ ≤ fixedUniqueClosure τ := by
  change (fixedUniqueClosure σ : Set K) ⊆ (fixedUniqueClosure τ : Set K)
  rw [fixedUniqueClosure_carrier, fixedUniqueClosure_carrier]
  apply closure_mono
  rintro _ ⟨x, rfl⟩
  exact ⟨f x, (DFunLike.congr_fun h x).symm⟩

theorem localShearLift23 {I L : Type} (f : F →+* E) (σ : F →+* K) (τ : E →+* K)
    (h : σ = τ.comp f) (V : I × Fin 4 → Matrix (Fin 2) (Fin 2) K)
    (label : L → I × Fin 4) (det : ∀ a, (V a).det = 1)
    (small : ∀ a r c, V a r c ∈ fixedUniqueClosure σ) :
    ∃ Γ : L × Fin 5 → fixedUniqueClosure τ,
      (∀ l, fiveShears (fun i => (fixedUniqueClosure τ).subtype (Γ (l,i))) = V (label l)) ∧
      ∀ l l', V (label l) = V (label l') → ∀ i, Γ (l,i) = Γ (l',i) :=
  localShear23 (fixedUniqueClosure τ) V label det
    (fun a r c => localShearClosureLE23 f σ τ h (small a r c))

#print axioms localShearClosureLE23
#print axioms localShearLift23
end Q484.Crystal.NeroFirstCopy
