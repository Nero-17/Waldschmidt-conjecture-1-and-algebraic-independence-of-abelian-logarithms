import Q484.Crystal.ExceptionNeroModeModel
import Q484.Crystal.ExceptionNeroGridFamily
namespace Q484.Crystal
noncomputable section
variable {L D I H R : Type} [Field L] [Algebra L ℂ] [Fintype D] [DecidableEq D]
    {N : ℕ} {m : D → ℕ}

def neroModeCombine (e : (Σ a, Fin (m a)) ≃ Fin N)
    (p q : Fin 4 → ℂ × ℂ) (tag : ∀ a, Fin (m a) → Fin 4) :
    ((∀ a, NeroBalanced (m a)) → ℂ) →ₗ[ℂ] (((Fin N → Fin 2) → ℂ) →ₗ[ℂ] ℂ) where
  toFun c := ∑ u, c u • neroBlockRow e (fun a => neroModeAtom p q (tag a) (u a))
  map_add' := by intro x y; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intro a x; simp [Finset.smul_sum,smul_smul]

set_option maxHeartbeats 800000 in
theorem exceptionNeroModeLegal [Fintype H] (e : (Σ a, Fin (m a)) ≃ Fin N)
    (p q : Fin 4 → L × L) (tag : ∀ a, Fin (m a) → Fin 4)
    (port : D → I) (G : H → I → Matrix (Fin 2) (Fin 2) L)
    (g : H → I → NeroSL ℂ)
    (hg : ∀ h i j k, (g h i).val j k = algebraMap L ℂ (G h i j k))
    (F : R → H → L) (φ : ((Fin N → Fin 2) → ℂ) →ₗ[ℂ] ℂ)
    (hm : φ ∈ Submodule.span ℂ (Set.range (fun u : ∀ a, NeroBalanced (m a) =>
        neroBlockRow e (fun a => neroModeAtom (neroModeCast p) (neroModeCast q) (tag a) (u a)))))
    (safe : ∀ r : Fin N → Fin 2, (fun h => φ (neroGridAction (fun j => port (e.symm j).1)
      (g h) (Pi.single r 1))) ∈ Submodule.span ℂ (Set.range fun z h => algebraMap L ℂ (F z h))) :
    φ ∈ Submodule.span ℂ
      ((fun v => neroModeCombine e (neroModeCast p) (neroModeCast q) tag
          (fun u => algebraMap L ℂ (v u))) ''
        {v | ∀ r, neroModeTest e p q tag port G r v ∈ Submodule.span L (Set.range F)}) := by
  classical
  obtain ⟨n,row,_,hrange,hb⟩ := exceptionNeroGridFamily F
  let M : Matrix H (Fin n) L := Matrix.of fun h j => F (row j) h
  let B := (M.map (algebraMap L ℂ)).mulVecLin
  let ι : (((∀ a, NeroBalanced (m a)) → L)) →ₗ[L] ((∀ a, NeroBalanced (m a)) → ℂ) :=
    LinearMap.pi fun u => (Algebra.linearMap L ℂ).comp (LinearMap.proj u)
  let κ : (Fin n → L) →ₗ[L] (Fin n → ℂ) :=
    LinearMap.pi fun u => (Algebra.linearMap L ℂ).comp (LinearMap.proj u)
  let C := neroModeCombine e (neroModeCast p) (neroModeCast q) tag
  let T (r : Fin N → Fin 2) : ((∀ a, NeroBalanced (m a)) → ℂ) →ₗ[ℂ] (H → ℂ) :=
    LinearMap.pi fun h => (LinearMap.applyₗ (R:=ℂ) (neroGridAction
      (fun j => port (e.symm j).1) (g h) (Pi.single r 1))).comp C
  have ht : ∀ r v h, T r (ι v) h = algebraMap L ℂ (neroModeTest e p q tag port G r v h) :=
    fun r v h => exceptionNeroModeModel e p q tag port G g hg r v h
  have descent := exceptionNeroModeGround ι κ (fun _ _ => rfl) (fun _ _ => rfl)
    T (neroModeTest e p q tag port G) B M.mulVecLin ht (hb κ (fun _ _ => rfl))
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hm
  change C c = φ at hc
  have good : c ∈ ⨅ r, (LinearMap.range B).comap (T r) := by
    rw [Submodule.mem_iInf]
    intro r
    change T r c ∈ LinearMap.range B
    rw [hrange]
    have h := safe r
    rw [← hc] at h
    exact h
  rw [← descent] at good
  rw [← hc]
  have mapped : C c ∈ Submodule.span ℂ (C '' (ι '' {v | ∀ r,
      neroModeTest e p q tag port G r v ∈ LinearMap.range M.mulVecLin})) := by
    rw [← Submodule.map_span]
    exact ⟨c,good,rfl⟩
  refine (Submodule.span_mono ?_) mapped
  rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
  refine ⟨v,?_,rfl⟩
  intro r
  have h := hv r
  rw [Matrix.range_mulVecLin] at h
  exact (Submodule.span_mono (show Set.range M.col ⊆ Set.range F by
    rintro _ ⟨j,rfl⟩; exact ⟨row j,rfl⟩)) h

#print axioms exceptionNeroModeLegal
end
end Q484.Crystal
