import Q484.Compression.ProductMatrix
import Q484.Crystal.ExceptionNeroGridKernel

namespace Q484.Crystal
noncomputable section
variable {I : Type} {n : ℕ} (port : Fin n → I)

def neroGridMatrix (g : I → NeroSL ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Q484.Compression.piMatrix (X := fun _ : Fin n => Fin 2)
    (Y := fun _ : Fin n => Fin 2) (fun j => (g (port j)).val)

theorem neroGridMatrix_apply (g : I → NeroSL ℂ) (r s : Fin n → Fin 2) :
    neroGridMatrix port g r s = ∏ j, (g (port j)).val (r j) (s j) := rfl

theorem neroGridMatrix_mul (g h : I → NeroSL ℂ) :
    neroGridMatrix port g * neroGridMatrix port h = neroGridMatrix port (neroGridMul g h) := by
  exact Q484.Compression.piMatrix_mul (X := fun _ : Fin n => Fin 2)
    (Y := fun _ : Fin n => Fin 2) (Z := fun _ : Fin n => Fin 2)
    (fun j => (g (port j)).val) (fun j => (h (port j)).val)

def neroGridAction (g : I → NeroSL ℂ) : Module.End ℂ ((Fin n → Fin 2) → ℂ) :=
  (neroGridMatrix port g).mulVecLin

theorem exceptionNeroGridAction (g h : I → NeroSL ℂ) (x : (Fin n → Fin 2) → ℂ) :
    neroGridAction port g (neroGridAction port h x) =
      neroGridAction port (neroGridMul g h) x := by
  change (neroGridMatrix port g).mulVec ((neroGridMatrix port h).mulVec x) =
    (neroGridMatrix port (neroGridMul g h)).mulVec x
  rw [Matrix.mulVec_mulVec,neroGridMatrix_mul]

#print axioms neroGridMatrix_mul
#print axioms exceptionNeroGridAction
end
end Q484.Crystal
