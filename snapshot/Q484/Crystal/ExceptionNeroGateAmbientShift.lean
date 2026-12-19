import Q484.Crystal.ExceptionNeroGateAmbient
import Q484.Crystal.ExceptionNeroGateSpan

namespace Q484.Crystal
open scoped Classical
variable {K I : Type} [Field K]

theorem exceptionNeroGateAmbientShift (k : ℕ) (A : I → NeroSL K)
    (f : (I → NeroSL K) → K) (hf : f ∈ neroGateAmbient K I k) :
    neroRightTranslate A f ∈ neroGateAmbient K I k := by
  let T : ((I → NeroSL K) → K) →ₗ[K] ((I → NeroSL K) → K) :=
    { toFun := neroRightTranslate A
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  suffices h : neroGateAmbient K I k ≤ (neroGateAmbient K I k).comap T from h hf
  apply Submodule.span_le.mpr
  rintro _ ⟨t,rfl⟩
  let col := fun (b : Fin k → Fin 2) (g : I → NeroSL K) =>
    ∏ j, (g (t j).1).val (t j).2.1 (b j)
  let coeff := fun b : Fin k → Fin 2 => ∏ j, (A (t j).1).val (b j) (t j).2.2
  have he : neroRightTranslate A (fun g : I → NeroSL K =>
      ∏ j, (g (t j).1).val (t j).2.1 (t j).2.2) =
      ∑ b, coeff b • col b := by
    funext g
    change (∏ j, ((g (t j).1).val * (A (t j).1).val) (t j).2.1 (t j).2.2) = _
    simp only [Matrix.mul_apply]
    rw [Fintype.prod_sum (κ := fun _ : Fin k => Fin 2)
      (fun j r => (g (t j).1).val (t j).2.1 r * (A (t j).1).val r (t j).2.2)]
    simp only [Finset.prod_mul_distrib, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  change neroRightTranslate A (fun g : I → NeroSL K =>
    ∏ j, (g (t j).1).val (t j).2.1 (t j).2.2) ∈ neroGateAmbient K I k
  rw [he]
  refine Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨fun j => ((t j).1, (t j).2.1, b j), rfl⟩

theorem exceptionNeroGateAmbient_le [Fintype I] (k : ℕ) (M : I → ℕ)
    (F : (I → NeroSL K) → K)
    (h : ∀ G ∈ neroEvenProducts K M, F * G ∈ neroGateAmbient K I k) :
    neroGateSpan M F ≤ neroGateAmbient K I k := by
  apply Submodule.span_le.mpr
  rintro _ ⟨A,G,hG,rfl⟩
  exact exceptionNeroGateAmbientShift k A _ (h G hG)

end Q484.Crystal
