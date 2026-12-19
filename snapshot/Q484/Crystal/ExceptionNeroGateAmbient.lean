import Q484.Crystal.ExceptionNeroGateFlat

namespace Q484.Crystal
open scoped Classical

noncomputable def neroGateAmbient (L I : Type) [Field L] (k : ℕ) :
    Submodule L ((I → NeroSL L) → L) :=
  Submodule.span L (Set.range fun t : Fin k → I × Fin 2 × Fin 2 =>
    fun g : I → NeroSL L => ∏ j, (g (t j).1).val (t j).2.1 (t j).2.2)

theorem exceptionNeroGateAmbientFinite (L I : Type) [Field L] [Fintype I] (k : ℕ) :
    FiniteDimensional L (neroGateAmbient L I k) := by
  unfold neroGateAmbient
  exact FiniteDimensional.span_of_finite L (Set.finite_range _)

theorem exceptionNeroGateAmbient {I L : Type} [Field L] {k : ℕ}
    (word : Fin k → I × Fin 4) (Φ : (Fin k → Fin 2) → L)
    (B : Fin 4 → Matrix (Fin 2) (Fin 2) L) (a : Fin k → Fin 2) :
    (fun g : I → NeroSL L =>
      neroGateFlatRead word Φ (fun l => B l.2 * (g l.1).val) a) ∈ neroGateAmbient L I k := by
  let f (r : Fin k → Fin 2) (g : I → NeroSL L) :=
    ∏ j, (g (word j).1).val (r j) (a j)
  have hf (r : Fin k → Fin 2) : f r ∈ neroGateAmbient L I k :=
    Submodule.subset_span ⟨fun j => ((word j).1,r j,a j),rfl⟩
  have h : (fun g : I → NeroSL L =>
      neroGateFlatRead word Φ (fun l => B l.2 * (g l.1).val) a) =
      ∑ u : Fin k → Fin 2, Φ u •
        ∑ r : Fin k → Fin 2, (∏ j, B (word j).2 (u j) (r j)) • f r := by
    funext g
    simp only [neroGateFlatRead,Matrix.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    refine Finset.sum_congr rfl fun u _ => congrArg (fun y => Φ u * y) ?_
    rw [Fintype.prod_sum (fun j r => B (word j).2 (u j) r * (g (word j).1).val r (a j))]
    simp only [Finset.prod_mul_distrib,f]
  rw [h]
  exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ <|
    Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (hf r)

#print axioms exceptionNeroGateAmbientFinite
#print axioms exceptionNeroGateAmbient
end Q484.Crystal
