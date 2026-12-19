import Q484.Crystal.ExceptionNeroRatGrid
import Q484.Crystal.ExceptionNeroPeterUnits
import Q484.Crystal.Unipotent

namespace Q484.Crystal
open MvPolynomial
noncomputable section

variable {I U : Type} [Finite I] [AddCommGroup U] [Module ℂ U]

def neroGridShears (z : I × Fin 5 → ℂ) (i : I) : NeroSL ℂ :=
  ⟨fiveShears (fun j => z (i,j)), fiveShears_det _⟩

def neroGridMul (g h : I → NeroSL ℂ) (i : I) : NeroSL ℂ :=
  ⟨(g i).val * (h i).val, by rw [Matrix.det_mul, (g i).property, (h i).property, one_mul]⟩

variable (n : ℕ) (nodes : I × Fin 5 → Fin (5*n+1) ↪ ℂ)
    (ρ : (I → NeroSL ℂ) → Module.End ℂ U) (φ : U →ₗ[ℂ] ℂ)

def neroGridReadout : U →ₗ[ℂ] ((I × Fin 5 → Fin (5*n+1)) → ℂ) :=
  LinearMap.pi fun b => φ.comp (ρ (neroGridShears (fun k => nodes k (b k))))

variable (poly : ∀ x : U, ∃ P : MvPolynomial (I × Fin 5) ℂ,
    P.totalDegree ≤ 5*n ∧ ∀ z, eval z P = φ (ρ (neroGridShears z) x))

include poly in
theorem exceptionNeroGridKernel (x : U) (hx : x ∈ LinearMap.ker (neroGridReadout n nodes ρ φ))
    (g : I → NeroSL ℂ) : φ (ρ g x) = 0 := by
  obtain ⟨P, hd, he⟩ := poly x
  have hz : P = 0 := by
    refine neroGridZero (fun _ => 5*n) nodes P
      (fun i => (degreeOf_le_totalDegree _ _).trans hd) ?_
    intro b
    rw [he]
    exact congrFun (LinearMap.mem_ker.mp hx) b
  choose z h using fun i => fiveShears_surj (g i).val (g i).property
  have hg : neroGridShears (fun k : I × Fin 5 => z k.1 k.2) = g := by
    funext i
    exact Subtype.ext (h i)
  have eq := he (fun k => z k.1 k.2)
  rw [hg, hz, map_zero] at eq
  exact eq.symm

include poly in
theorem exceptionNeroGridRight
    (mul : ∀ g h x, ρ g (ρ h x) = ρ (neroGridMul g h) x)
    (h : I → NeroSL ℂ) (x : U) (hx : x ∈ LinearMap.ker (neroGridReadout n nodes ρ φ)) :
    ρ h x ∈ LinearMap.ker (neroGridReadout n nodes ρ φ) := by
  apply LinearMap.mem_ker.mpr
  funext b
  change φ (ρ (neroGridShears (fun k => nodes k (b k))) (ρ h x)) = 0
  rw [mul]
  exact exceptionNeroGridKernel n nodes ρ φ poly x hx _

include poly in
theorem exceptionNeroGridStar (K : U → U) (twist : (I → NeroSL ℂ) → I → NeroSL ℂ)
    (intertwine : ∀ g x, φ (ρ g (K x)) = star (φ (ρ (twist g) x)))
    (x : U) (hx : x ∈ LinearMap.ker (neroGridReadout n nodes ρ φ)) :
    K x ∈ LinearMap.ker (neroGridReadout n nodes ρ φ) := by
  apply LinearMap.mem_ker.mpr
  funext b
  change φ (ρ (neroGridShears (fun k => nodes k (b k))) (K x)) = 0
  rw [intertwine, exceptionNeroGridKernel n nodes ρ φ poly x hx, star_zero]

#print axioms exceptionNeroGridKernel
#print axioms exceptionNeroGridRight
#print axioms exceptionNeroGridStar
end
end Q484.Crystal
