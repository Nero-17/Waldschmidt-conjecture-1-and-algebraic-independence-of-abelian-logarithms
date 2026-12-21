import Q484.Crystal.ExceptionNeroSquareBlock
import Q484.Crystal.Unipotent

namespace Q484.Crystal
open MvPolynomial
variable {d₀ : ℕ}

theorem exceptionNeroSquareBlockMap {R S : Type} [CommRing R] [CommRing S]
    (E : Fin 3 → Matrix (Fin d₀) (Fin 2) R)
    (P : Fin 3 → Matrix (Fin 2) (Fin d₀) R)
    (B : Fin 3 → Matrix (Fin 2) (Fin 2) R) (f : R →+* S) :
    (neroSquareBlock E P B).map f = neroSquareBlock
      (fun a => (E a).map f) (fun a => (P a).map f) (fun a => (B a).map f) := by
  ext i j
  simp [neroSquareBlock,Matrix.sum_apply,Matrix.mul_apply,Matrix.one_apply,
    map_sum,apply_ite f]

def neroSquareShears {R : Type} [CommRing R] (z : Fin 5 → R) :
    Matrix (Fin 2) (Fin 2) R :=
  !![1,z 0;0,1] * !![1,0;z 1,1] * !![1,z 2;0,1] * !![1,0;z 3,1] * !![1,z 4;0,1]

theorem exceptionNeroSquareShears {R K : Type} [CommRing R] [Field K]
    (z : Fin 5 → R) (f : R →+* K) :
    (neroSquareShears z).map f = fiveShears (fun i => f (z i)) := by
  have hu (x : R) : (!![1,x;0,1]).map f = upperShear (f x) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperShear]
  have hl (x : R) : (!![1,0;x,1]).map f = lowerShear (f x) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lowerShear]
  simp only [neroSquareShears,Matrix.map_mul,hu,hl,fiveShears]

variable (E : Fin 3 → Matrix (Fin d₀) (Fin 2) ℚ)
    (P : Fin 3 → Matrix (Fin 2) (Fin d₀) ℚ)

noncomputable def neroSquareT : Matrix (Fin d₀) (Fin d₀) (MvPolynomial (Fin 5) ℚ) :=
  neroSquareBlock (fun a => (E a).map C) (fun a => (P a).map C)
    (fun _ => neroSquareShears X)

theorem exceptionNeroSquareEval (z : Fin 5 → ℂ) :
    (neroSquareT E P).map (eval₂Hom (Rat.castHom ℂ) z) =
    neroSquareBlock (fun a => (E a).map (Rat.castHom ℂ))
      (fun a => (P a).map (Rat.castHom ℂ)) (fun _ => fiveShears z) := by
  rw [neroSquareT,exceptionNeroSquareBlockMap]
  have hc {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
      (A.map C).map (eval₂Hom (Rat.castHom ℂ) z) = A.map (Rat.castHom ℂ) := by
    ext i j
    simp
  simp only [hc,exceptionNeroSquareShears,eval₂Hom_X']

theorem exceptionNeroSquareAct (hp : ∀ i j, P i * E j = if i = j then 1 else 0) :
    ∀ z : Fin 5 → ℂ, ∃ x : Fin 5 → ℂ, ∀ a,
      (neroSquareT E P).map (eval₂Hom (Rat.castHom ℂ) x) * (E a).map (Rat.castHom ℂ) =
        (E a).map (Rat.castHom ℂ) * fiveShears z := by
  intro z
  refine ⟨z,fun a => ?_⟩
  rw [exceptionNeroSquareEval]
  apply exceptionNeroSquareBlock
  intro i j
  rw [← Matrix.map_mul,hp]
  split <;> ext x y <;> by_cases hxy : x = y <;> simp [Matrix.one_apply,hxy]

theorem exceptionNeroSquareDet : (neroSquareT E P).det ≠ 0 := by
  have h : fiveShears (fun _ => (0 : ℂ)) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fiveShears,upperShear,lowerShear,Matrix.mul_apply,Fin.sum_univ_two]
  have he : (neroSquareT E P).map (eval₂Hom (Rat.castHom ℂ) (fun _ => 0)) = 1 := by
    rw [exceptionNeroSquareEval]
    simp [h,neroSquareBlock]
  intro hd
  have e := congrArg (eval₂Hom (Rat.castHom ℂ) (fun _ : Fin 5 => 0)) hd
  rw [RingHom.map_det,map_zero] at e
  change ((neroSquareT E P).map (eval₂Hom (Rat.castHom ℂ) (fun _ => 0))).det = 0 at e
  rw [he,Matrix.det_one] at e
  exact one_ne_zero e

#print axioms exceptionNeroSquareAct
#print axioms exceptionNeroSquareDet
end Q484.Crystal
