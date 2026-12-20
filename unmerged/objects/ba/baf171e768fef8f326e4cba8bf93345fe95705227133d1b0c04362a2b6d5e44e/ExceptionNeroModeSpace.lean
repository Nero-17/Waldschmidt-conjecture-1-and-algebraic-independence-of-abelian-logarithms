import Q484.Crystal.ExceptionNeroOrderedActive
namespace Q484.Crystal
noncomputable section
open Finset

def neroModeSpace {N : ℕ} (p q : Fin 4 → ℂ × ℂ) (tag : Fin N → Fin 4) :=
  Submodule.span ℂ (Set.range (fun u : {u : Fin N → Fin 2 //
    (univ.filter (fun j => u j = 0)).card = (univ.filter (fun j => u j = 1)).card} =>
    neroTensorRow (fun j => let a := if u.val j = 0 then p (tag j) else q (tag j); ![a.1,a.2])))

def neroSigns : Fin 5 → Fin 4 → Fin 2 :=
  ![![0,1,0,1],![0,1,1,0],![1,0,0,1],![0,0,1,1],![1,1,0,0]]

theorem exceptionNeroModeFour (p q : Fin 4 → ℂ × ℂ) (c : Fin 5 → ℂ) :
    neroFourRow p q c ∈ neroModeSpace p q id := by
  unfold neroFourRow
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨⟨neroSigns i,?_⟩,?_⟩
  · fin_cases i <;> decide
  · apply congrArg neroTensorRow
    funext j
    fin_cases i <;> fin_cases j <;> rfl

theorem exceptionNeroModePhysical (p q : Fin 4 → ℂ × ℂ) (R U : Fin 4 → Fin 5 → ℂ)
    (d : Fin 4) (ℓ : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) :
    neroPhysicalRow p q R U d ℓ ∈ neroModeSpace p q id := by
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (exceptionNeroModeFour p q (R d)))
    (Submodule.smul_mem _ _ (exceptionNeroModeFour p q (U d)))

theorem exceptionNeroModeTail (p q : Fin 4 → ℂ × ℂ) (i : Fin 4) :
    neroTensorRow ![![(p i).1,(p i).2],![(q i).1,(q i).2]] ∈
      neroModeSpace p q (fun _ : Fin 2 => i) := by
  apply Submodule.subset_span
  refine ⟨⟨![0,1],by decide⟩,?_⟩
  apply congrArg neroTensorRow
  funext j
  fin_cases j <;> rfl

theorem exceptionNeroModeDet (p q : Fin 4 → ℂ × ℂ) (i : Fin 4) :
    neroOrderedDet (p i) (q i) ∈ neroModeSpace p q (fun _ : Fin 2 => i) := by
  apply Submodule.sub_mem _ (exceptionNeroModeTail p q i)
  apply Submodule.subset_span
  refine ⟨⟨![1,0],by decide⟩,?_⟩
  apply congrArg neroTensorRow
  funext j
  fin_cases j <;> rfl

#print axioms exceptionNeroModePhysical
#print axioms exceptionNeroModeDet
end
end Q484.Crystal

