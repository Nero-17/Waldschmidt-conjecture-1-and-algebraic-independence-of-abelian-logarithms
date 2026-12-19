import Q484.Crystal.ExceptionNeroFirstGamma
import Q484.Crystal.ExceptionNeroGateFlat
import Q484.Crystal.ExceptionNeroGridAction

namespace Q484.Crystal.NeroFirstCopy
noncomputable section
open Classical

variable {I J K H : Type} [Field K] {k : ℕ} (w : J → Fin k → I × Fin 4)

theorem firstFlat (B : I × Fin 4 → Matrix (Fin 2) (Fin 2) K)
    (Φ x : (Fin k → Fin 2) → K) (j : J) :
    (∑ a, Φ a * (localTensor w B j).mulVec x a) =
      ∑ r, neroGateFlatRead (w j) Φ B r * x r := by
  simp only [Matrix.mulVec, dotProduct, localTensor, Matrix.of_apply,
    neroGateFlatRead, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem firstFlat_single (B : I × Fin 4 → Matrix (Fin 2) (Fin 2) K)
    (Φ : (Fin k → Fin 2) → K) (j : J) (r : Fin k → Fin 2) :
    (∑ a, Φ a * (localTensor w B j).mulVec (Pi.single r 1) a) =
      neroGateFlatRead (w j) Φ B r := by
  rw [firstFlat]
  simp [Pi.single_apply]

theorem firstFlat_mem [Fintype J] (B : H → I × Fin 4 → Matrix (Fin 2) (Fin 2) K)
    (Φ : J → (Fin k → Fin 2) → K) (W : Submodule K (H → K))
    (cols : ∀ j r, (fun h => neroGateFlatRead (w j) (Φ j) (B h) r) ∈ W)
    (x : J × (Fin k → Fin 2) → K) :
    (fun h => ∑ j, ∑ a, Φ j a * (localTensor w (B h) j).mulVec
      (fun b => x (j,b)) a) ∈ W := by
  have he : (fun h => ∑ j, ∑ a, Φ j a * (localTensor w (B h) j).mulVec
      (fun b => x (j,b)) a) =
      ∑ j, ∑ r, x (j,r) • (fun h => neroGateFlatRead (w j) (Φ j) (B h) r) := by
    funext h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [firstFlat]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  rw [he]
  exact W.sum_mem fun j _ => W.sum_mem fun r _ => W.smul_mem _ (cols j r)

theorem firstFlatGrid (B : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (Φ x : (Fin k → Fin 2) → ℂ) (j : J) (g : I → NeroSL ℂ) :
    (∑ a, Φ a * (localTensor w (fun l => B l * (g l.1).val) j).mulVec x a) =
      ∑ r, neroGateFlatRead (w j) Φ B r *
        neroGridAction (fun s => (w j s).1) g x r := by
  rw [localTensor_mul w B (fun l => (g l.1).val) j]
  simp only [← Matrix.mulVec_mulVec]
  exact firstFlat w B Φ ((localTensor w (fun l => (g l.1).val) j).mulVec x) j

theorem firstFlatMode {D : Type} [Fintype D] [DecidableEq D] [DecidableEq I]
    {m : D → ℕ} (σ : (Σ a, Fin (m a)) ≃ Fin k)
    (p q : Fin 4 → K × K) (tag : ∀ a, Fin (m a) → Fin 4) (port : D → I)
    (G : H → I → NeroSL K) (v : (∀ a, NeroBalanced (m a)) → K)
    (j : J) (hw : w j = fun s => (port (σ.symm s).1, tag (σ.symm s).1 (σ.symm s).2)) :
    ∃ Φ : (Fin k → Fin 2) → K,
      (∀ u, Φ u ≠ 0 → ∀ i, (∑ s, if (w j s).1 = i then
        (if u s = 0 then (1 : ℤ) else -1) else 0) = 0) ∧
      ∀ h (x : (Fin k → Fin 2) → K),
        (∑ a, Φ a * (localTensor w (fun l => neroModeMatrix p q l.2 * (G h l.1).val) j).mulVec x a)
          = ∑ r, neroModeTest σ p q tag port (fun z i => (G z i).val) r v h * x r := by
  obtain ⟨Φ, hb, hΦ⟩ := exceptionNeroFlatTest σ p q tag port G v
  refine ⟨Φ, by rw [hw]; exact hb, ?_⟩
  intro h x
  rw [firstFlat, hw]
  exact Finset.sum_congr rfl fun r _ => congrArg (fun z => z * x r) (congrFun (hΦ r) h).symm

end
end Q484.Crystal.NeroFirstCopy
