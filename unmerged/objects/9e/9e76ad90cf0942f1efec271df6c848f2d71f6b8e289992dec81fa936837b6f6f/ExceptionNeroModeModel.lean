import Q484.Crystal.ExceptionNeroModeColumn
import Q484.Crystal.ExceptionNeroModeGround
namespace Q484.Crystal
noncomputable section
variable {L D I H : Type} [Field L] [Algebra L ℂ] [Fintype D] [DecidableEq D]
    {N : ℕ} {m : D → ℕ}

def neroModeTest (e : (Σ a, Fin (m a)) ≃ Fin N)
    (p q : Fin 4 → L × L) (tag : ∀ a, Fin (m a) → Fin 4)
    (port : D → I) (G : H → I → Matrix (Fin 2) (Fin 2) L) (r : Fin N → Fin 2) :
    ((∀ a, NeroBalanced (m a)) → L) →ₗ[L] (H → L) :=
  (Matrix.of fun h (u : ∀ a, NeroBalanced (m a)) =>
    ∏ a, ∏ j, (neroModeMatrix p q (tag a j) * G h (port a))
      ((u a).val j) (r (e ⟨a,j⟩))).mulVecLin

def neroModeCast (p : Fin 4 → L × L) (i : Fin 4) :=
  (algebraMap L ℂ (p i).1, algebraMap L ℂ (p i).2)

theorem exceptionNeroModeModel (e : (Σ a, Fin (m a)) ≃ Fin N)
    (p q : Fin 4 → L × L) (tag : ∀ a, Fin (m a) → Fin 4)
    (port : D → I) (G : H → I → Matrix (Fin 2) (Fin 2) L)
    (g : H → I → NeroSL ℂ)
    (hg : ∀ h i j k, (g h i).val j k = algebraMap L ℂ (G h i j k))
    (r : Fin N → Fin 2) (v : (∀ a, NeroBalanced (m a)) → L) (h : H) :
    (∑ u, algebraMap L ℂ (v u) • neroBlockRow e
      (fun a => neroModeAtom (neroModeCast p) (neroModeCast q) (tag a) (u a)))
      (neroGridAction (fun j => port (e.symm j).1) (g h) (Pi.single r 1)) =
    algebraMap L ℂ (neroModeTest e p q tag port G r v h) := by
  have cast (i : Fin 4) (j k : Fin 2) :
      neroModeMatrix (neroModeCast p) (neroModeCast q) i j k =
      algebraMap L ℂ (neroModeMatrix p q i j k) := by
    fin_cases j <;> fin_cases k <;> rfl
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,exceptionNeroModeColumn]
  change _ = algebraMap L ℂ (∑ u : ∀ a, NeroBalanced (m a),
    (∏ a, ∏ j, (neroModeMatrix p q (tag a j) * G h (port a))
      ((u a).val j) (r (e ⟨a,j⟩))) * v u)
  rw [map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_mul,mul_comm]
  simp only [map_prod,Matrix.mul_apply,map_sum,map_mul,cast,hg]

#print axioms exceptionNeroModeModel
end
end Q484.Crystal
