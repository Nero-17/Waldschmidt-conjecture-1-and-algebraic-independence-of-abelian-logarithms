import Q484.Crystal.ExceptionNeroDerivative
namespace Q484.Crystal
open Polynomial
variable {K I : Type} [Field K]

def neroRowLeft (a b : I → K) (i : I) (g : Matrix (Fin 2) (Fin 2) K) : K :=
  a i * g 0 0 + b i * g 1 0

def neroRowRight (a b : I → K) (i : I) (g : Matrix (Fin 2) (Fin 2) K) : K :=
  a i * g 0 1 + b i * g 1 1

theorem exceptionNeroPhysicalDet (a b : I → K) (i k : I)
    (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det = 1) :
    neroRowLeft a b i g * neroRowRight a b k g -
      neroRowRight a b i g * neroRowLeft a b k g = a i * b k - b i * a k := by
  rw [Matrix.det_fin_two] at hg
  unfold neroRowLeft neroRowRight
  linear_combination (a i * b k - b i * a k) * hg

theorem exceptionNeroPhysicalRank (s : Finset I) (a b : I → K) (x y z : K) :
    (∏ i ∈ s, neroLine (neroRowLeft a b i !![x,x*z;y,y*z])
      (neroRowRight a b i !![x,x*z;y,y*z])) =
    C (∏ i ∈ s, (a i*x+b i*y)) * (1+C z*X)^s.card := by
  have hr (i : I) : neroLine (neroRowLeft a b i !![x,x*z;y,y*z])
      (neroRowRight a b i !![x,x*z;y,y*z]) = C (a i*x+b i*y) * (1+C z*X) := by
    change C (a i*x+b i*y) + C (a i*(x*z)+b i*(y*z))*X = _
    simp only [map_mul,map_add]
    ring
  simp_rw [hr]
  rw [Finset.prod_mul_distrib,Finset.prod_const]
  exact congrArg (fun p : K[X] => p * (1+C z*X)^s.card)
    (map_prod (C : K →+* K[X]) (fun i => a i*x+b i*y) s).symm

#print axioms exceptionNeroPhysicalDet
#print axioms exceptionNeroPhysicalRank
end Q484.Crystal



