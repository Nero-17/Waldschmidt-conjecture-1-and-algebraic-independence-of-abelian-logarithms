import Q484.Katz.Entry77Pair
import Q484.Katz.Entry77Solution

namespace Q484.Katz
open Q484.Crystal MvPolynomial
set_option maxHeartbeats 1400000
variable {R K L : Type} [CommRing R] [Field K] [CharZero K]
  [Field L] [CharZero L] [Algebra L K] [DecidableEq L] [IsAlgClosed L]
  [Algebra.IsAlgebraic ℚ L] [IsScalarTower ℚ L K]
  {prime : ℕ} [Fact prime.Prime] {B : Matrix (Fin 2) (Fin 2) K}

theorem Entry77Pure.solution (h : Entry77Pure L prime B) (t₀ t e : L)
    (D : R →+ R) (prodRule : ∀ a b, D (a * b) = D a * b + a * D b)
    (center endpoint : R →+* K)
    (constant : ∀ a, D a = 0 → endpoint a = center a)
    (x : R) (H : Matrix (Fin 2) (Fin 2) R)
    (system : H.map D = !![0,1;-(x*(x-1)),0] * H)
    (init : H.map center = !![1,0;0,1])
    (transport : H.map endpoint * legendreShiftR (algebraMap L K t₀) * B =
      legendreShiftR (algebraMap L K t))
    (f g : R) (hf : D (D f) = -(x*(x-1))*f) (hg : D (D g) = -(x*(x-1))*g)
    (f0 : center f = 1) (g0 : center g = 0)
    (df0 : center (D f) = algebraMap L K e) (dg0 : center (D g) = 1) :
    endpoint f * endpoint (D g) - endpoint g * endpoint (D f) = 1 ∧
      ∀ p : MvPolynomial (Fin 2 × Fin 2) L,
      aeval (fun ij => (!![endpoint f,endpoint g;endpoint (D f),endpoint (D g)] :
        Matrix (Fin 2) (Fin 2) K) ij.1 ij.2) p = 0 ↔
        X (0,0) * X (1,1) - X (0,1) * X (1,0) - 1 ∣ p := by
  refine h.wronskian t₀ t e _ transport _ _ _ _ ?_
  obtain ⟨u,v,hu,hv,u0,v0,du0,dv0,hH⟩ :=
    entry77_solution_extract D center endpoint x 0 H system init
  obtain ⟨a,b⟩ := entry77_pair D prodRule center endpoint constant x u v f _ hu hv hf u0 v0 du0 dv0 df0
  obtain ⟨c,d⟩ := entry77_pair D prodRule center endpoint constant x u v g _ hu hv hg u0 v0 du0 dv0 dg0
  rw [a,b,c,d,f0,g0,hH]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [legendreShiftC,Matrix.mul_apply,Fin.sum_univ_two]

#print axioms Entry77Pure.solution
end Q484.Katz
