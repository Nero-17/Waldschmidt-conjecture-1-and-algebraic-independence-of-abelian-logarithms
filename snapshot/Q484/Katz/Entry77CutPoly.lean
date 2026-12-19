import Q484.Katz.Entry77PureCut
namespace Q484.Katz
open Q484.Crystal Q484.Readout MvPolynomial
noncomputable section
variable {F K V I J : Type} [Field F] [NormedField K]

def entry77CutCoord (D : Matrix (Fin 2) (Fin 2) F) (idx : Fin 2 × Fin 2 → V) :
    Col I J → MvPolynomial V F
  | .moving i j => ∑ a, C (D i a) * X (idx (a,j))
  | .scalar => 1
  | .fixed i j => if i = j then 1 else 0
  | _ => 0

def entry77CutPoly (D : Matrix (Fin 2) (Fin 2) F) (idx : Fin 2 × Fin 2 → V)
    {k : ℕ} (w : Fin k → Col I J) : MvPolynomial V F :=
  ∏ i, entry77CutCoord D idx (w i)

theorem entry77CutCoord_eval (D : Matrix (Fin 2) (Fin 2) F) (idx : Fin 2 × Fin 2 → V)
    (σ : F →+* K) (pt : V → K) (B : Matrix (Fin 2) (Fin 2) K)
    (hb : ∀ i j, pt (idx (i,j)) = B i j) (s : Col I J) :
    eval pt (MvPolynomial.map σ (entry77CutCoord D idx s)) =
      entry77PureCut I J B (D.map σ) s := by
  cases s <;> simp [entry77CutCoord,entry77PureCut,Q484.JointCrystal.jetDirection,
    Matrix.mul_apply,Matrix.one_apply,hb,apply_ite]

theorem entry77CutPoly_eval (D : Matrix (Fin 2) (Fin 2) F) (idx : Fin 2 × Fin 2 → V)
    (σ : F →+* K) (pt : V → K) (B : Matrix (Fin 2) (Fin 2) K)
    (hb : ∀ i j, pt (idx (i,j)) = B i j) {k : ℕ} (w : Fin k → Col I J) :
    eval pt (MvPolynomial.map σ (entry77CutPoly D idx w)) =
      pureCoordinates k (entry77PureCut I J B (D.map σ)) w := by
  simp only [entry77CutPoly,map_prod,pureCoordinates,entry77CutCoord_eval D idx σ pt B hb]

#print axioms entry77CutPoly_eval
end
end Q484.Katz

