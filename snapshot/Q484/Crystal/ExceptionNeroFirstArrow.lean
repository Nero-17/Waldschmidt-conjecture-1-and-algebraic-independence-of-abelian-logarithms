import Q484.Crystal.ExceptionNeroFirstAction

namespace Q484.Crystal.NeroFirstCopy
noncomputable section
open Classical Q484.Tensor

variable {I J K : Type} [CommRing K] {k d : ℕ}
    (w : J → Fin k → I × Fin 4) (first : Fin k)
    (B : I × Fin 4 → Matrix (Fin 2) (Fin 2) K)
    (e : Coord I J ≃ Fin d)

theorem localTensor_mul (C : I × Fin 4 → Matrix (Fin 2) (Fin 2) K) (j : J) :
    localTensor w (fun l => B l * C l) j = localTensor w B j * localTensor w C j := by
  ext a b
  simp only [localTensor, Matrix.of_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum (κ := fun _ : Fin k => Fin 2)
    (fun s i => B (w j s) (a s) i * C (w j s) i (b s))]
  simp only [Finset.prod_mul_distrib]

def firstAct (g : I → Matrix (Fin 2) (Fin 2) K)
    (x : J × (Fin k → Fin 2) → K) (p : J × (Fin k → Fin 2)) : K :=
  (localTensor w (fun l => g l.1) p.1).mulVec (fun b => x (p.1,b)) p.2

variable [Fintype J]

def firstA : (J × (Fin k → Fin 2) → K) →ₗ[K] ((Fin k → Fin d) → K) where
  toFun x t := rightInput w first
    (fun j => (localTensor w B j).mulVec (fun b => x (j,b))) (e.symm ∘ t)
  map_add' x y := by
    have h : (fun j => (localTensor w B j).mulVec (fun b => (x + y) (j,b))) =
        (fun j => (localTensor w B j).mulVec (fun b => x (j,b))) +
        (fun j => (localTensor w B j).mulVec (fun b => y (j,b))) := by
      funext j
      exact map_add (localTensor w B j).mulVecLin (fun b => x (j,b)) (fun b => y (j,b))
    funext t
    rw [h, map_add]
    rfl
  map_smul' r x := by
    have h : (fun j => (localTensor w B j).mulVec (fun b => (r • x) (j,b))) =
        r • (fun j => (localTensor w B j).mulVec (fun b => x (j,b))) := by
      funext j
      exact map_smul (localTensor w B j).mulVecLin r (fun b => x (j,b))
    funext t
    rw [h, map_smul]
    rfl

theorem firstA_action (G : I × Fin 4 → Matrix (Fin 2) (Fin 2) K)
    (g : I → Matrix (Fin 2) (Fin 2) K) (h : ∀ l, G l * B l = B l * g l.1)
    (x : J × (Fin k → Fin 2) → K) :
    (tensorMatrix k (physical w first G e)).mulVec (firstA w first B e x) =
      firstA w first B e (firstAct w g x) := by
  have step (j : J) :
      (localTensor w G j).mulVec ((localTensor w B j).mulVec (fun b => x (j,b))) =
      (localTensor w B j).mulVec (fun b => firstAct w g x (j,b)) := by
    change _ = (localTensor w B j).mulVec
      ((localTensor w (fun l => g l.1) j).mulVec (fun b => x (j,b)))
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← localTensor_mul, ← localTensor_mul,
      show (fun l => G l * B l) = (fun l => B l * g l.1) from funext h]
  have ha := act_rightInput w first G e
    (fun j => (localTensor w B j).mulVec (fun b => x (j,b)))
  rw [show (fun j => (localTensor w G j).mulVec
      ((localTensor w B j).mulVec (fun b => x (j,b)))) =
      (fun j => (localTensor w B j).mulVec (fun b => firstAct w g x (j,b))) from funext step] at ha
  exact ha

open MvPolynomial
theorem firstArrow {L Γ θ : Type} [Field L] [Algebra L ℂ]
    (R : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (ι : (J × (Fin k → Fin 2) → L) →ₗ[L] (J × (Fin k → Fin 2) → ℂ))
    (hi : ∀ x p, ι x p = algebraMap L ℂ (x p))
    (g : Γ → I → Matrix (Fin 2) (Fin 2) L)
    (T : Matrix (Fin d) (Fin d) (MvPolynomial θ ℚ))
    (realize : ∀ u, ∃ t : θ → ℂ, ∃ G : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℂ,
      T.map (eval₂Hom (Rat.castHom ℂ) t) = physical w first G e ∧
      ∀ l, G l * R l = R l * (g u l.1).map (algebraMap L ℂ)) :
    ∀ u, ∃ t : θ → ℂ, ∀ x,
      (tensorMatrix k (T.map (eval₂Hom (Rat.castHom ℂ) t))).mulVec (firstA w first R e (ι x)) =
        firstA w first R e (ι (firstAct w (g u) x)) := by
  intro u
  obtain ⟨t,G,ht,hG⟩ := realize u
  refine ⟨t, fun x => ?_⟩
  rw [ht, firstA_action w first R e G (fun i => (g u i).map (algebraMap L ℂ)) hG]
  apply congrArg (firstA w first R e)
  funext p
  simp only [hi, firstAct, Matrix.mulVec, dotProduct, localTensor, Matrix.of_apply,
    Matrix.map_apply, map_sum, map_mul, map_prod]

end
end Q484.Crystal.NeroFirstCopy
